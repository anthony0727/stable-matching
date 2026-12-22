"use strict";

// check_visuals.py supplies reference answers from the independent Python code.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const vm = require("node:vm");
const [cases, replays, orders] = JSON.parse(fs.readFileSync(0, "utf8"));

const modules = {
  Bounds: require("../docs/bounds.js"),
  Engine: require("../docs/engine.js"),
  Replay: require("../docs/replay.js"),
};

// Load the same scripts in page order, with neither require nor module defined.
const context = vm.createContext({});
for (const file of ["bounds", "engine", "replay"]) {
  const path = require.resolve(`../docs/${file}.js`);
  vm.runInContext(fs.readFileSync(path, "utf8"), context, {filename: path});
}
const browser = vm.runInContext("({Bounds, Engine, Replay})", context);

for (const [runtime, {Bounds, Engine, Replay}] of [["Node", modules], ["page", browser]]) {
  function compare(api, [name, args, expected]) {
    const result = api[name](...args);
    // Copy browser arrays into this realm for strict prototype comparison.
    const actual = runtime === "page" ? structuredClone(result) : result;
    const want = name === "gap" && expected !== null ? BigInt(expected) : expected;
    assert.deepEqual(actual, want, `${runtime}: ${name}(${args})`);
  }

  for (const row of cases) {
    compare(["ceiling", "interval", "gap"].includes(row[0]) ? Bounds : Engine, row);
  }
  for (const row of replays) compare(Replay, row);

  // The player and the preview must show the very run that produced the outcome.
  for (const size of [4, 8, 12]) {
    const {n, market, events, ranks} = Replay.cascade(size);
    assert.deepEqual(structuredClone(ranks), orders[size]);
    assert.equal(n, size);
    assert.deepEqual(events, Replay.chain(n));
    assert.deepEqual(market, Engine.cascade(n, 2*n, 0));
    assert.deepEqual(events.at(-1).held, market.after.assignment);
    assert.equal(new Set(events.map(event => event.held)).size, events.length);
  }
  for (const n of [3, 6, 24, "4", undefined]) assert.throws(() => Replay.chain(n));
  for (const args of [[8, 1], [12, 0], [12, 5], [24, 11], [100, 49], [12, 1.5],
                      ["12", 1], [12, "1"], [12]]) {
    assert.throws(() => Replay.layers(...args));
  }
  assert.throws(() => Engine.opening(0, 0));
  assert.throws(() => Engine.squares(Array(50).fill(0), true));
  assert.throws(() => Engine.cascade(8, 7, 0));
  assert.throws(() => Bounds.interval(6, 12, 2));
  assert.throws(() => Bounds.ceiling(3, 9, 1));
  assert.throws(() => Bounds.gap(9, 82));
}

console.log(`PASS: ${cases.length} visual checks`);
console.log(`PASS: ${replays.length} replay cases`);
