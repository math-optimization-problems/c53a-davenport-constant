# Third-Party Notices

## MIT Components

Twelve foundational modules in `DavenportC53/` (`Statement.lean`, `Defs.lean`, `GroupRingOlson.lean`, `FreezeSchmid.lean`, `DoubleDavenport.lean`, `HanZhang.lean`, `SmallPrimes.lean`, `Telescoping.lean`, `ReiherSq.lean`, `TwoPack.lean`, `SteinitzTwoPack.lean`, and `MatroidUnion.lean`) are adapted from the MIT-licensed Lean 4 developments of:

- Chucheng Xiang (`https://github.com/xccElephant/davenport-c53-lean`, commit `e4b3504d00e5fd0be5e4bfd9a301fb6e8edc7e8d`),
- Lluís Eriksson (`https://github.com/lluiseriksson/davenport-c53-steinitz`, commit `0ecb48741c3068a0140c70d56362acf8285ad379`), and
- Anders Houlberg (`https://github.com/joangorting/ainders-davenport-c3-palomar-53a`, commit `a4a4dcfd0e36cf793d7f57cb8fb857ecf6ff86b3`).

Their original copyright notices are preserved in the root [MIT License](../LICENSE).

## Apache-2.0 Components

Copyright 2026 The Formal Conjectures Authors.

The definitions `Constant53.davenportConstant`, `Constant53.normalizedDavenport`, and `Constant53.C53`, together with the statements `Constant53.c53_lower_bound` and `Constant53.c53_upper_bound`, are adapted from [Formal Conjectures PR #9075](https://github.com/google-deepmind/formal-conjectures/pull/9075) (reference commit `5073b51bc77aecad714ec80d65910db1a14c2616`), licensed under the [Apache License, Version 2.0](LICENSES/Apache-2.0.txt).

Changes relative to PR #9075: `Challenge.lean` and `DavenportC53/Statement.lean` import Mathlib modules directly in place of `FormalConjecturesUtil`, omit upstream attributes and the open exact-value problem, use an explicit `NeZero n` proof term inside `normalizedDavenport` so exported auxiliary declarations stay identical across both files, and add the two stronger upper-bound statements `Constant53.c53_le_229_div_71` and `Constant53.c53_lt_461_div_142`.
