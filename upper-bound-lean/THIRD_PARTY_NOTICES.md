# Third-Party Notices

## MIT Components

Twelve foundational modules in `DavenportC53/` are inherited with their original copyright notices preserved verbatim in each file header and in the root [MIT License](../LICENSE):

- **Ported from Chucheng Xiang** (`https://github.com/xccElephant/davenport-c53-lean`, commit `e4b3504d00e5fd0be5e4bfd9a301fb6e8edc7e8d`, MIT; 7 modules): `Defs.lean`, `GroupRingOlson.lean`, `FreezeSchmid.lean`, `DoubleDavenport.lean`, `HanZhang.lean`, `SmallPrimes.lean`, and `Telescoping.lean`.
- **Inherited from Anders Houlberg** (`https://github.com/joangorting/ainders-davenport-c3-palomar-53a`, commit `a4a4dcfd0e36cf793d7f57cb8fb857ecf6ff86b3`, MIT; 5 modules):
  - `ReiherSq.lean` and `MatroidUnion.lean` (`Copyright (c) 2026 Anders Houlberg`);
  - `TwoPack.lean` and `SteinitzTwoPack.lean` (`Copyright (c) 2026 Lluís Eriksson, Anders Houlberg`; headers record that these formalize Lemmas 3.1–3.2 and Theorem 3.3 of Eriksson (2026) with no code copied from `https://github.com/lluiseriksson/davenport-c53-steinitz`);
  - `Statement.lean` (`Copyright (c) 2026 Chucheng Xiang, Lluís Eriksson, Anders Houlberg`; header preserved verbatim — definitions are adapted from Formal Conjectures PR #9075 under Apache-2.0 as detailed below).

## Apache-2.0 Components

Copyright 2026 The Formal Conjectures Authors.

The definitions `Constant53.davenportConstant`, `Constant53.normalizedDavenport`, and `Constant53.C53` (in `Challenge.lean` and `DavenportC53/Statement.lean`), together with the statements `Constant53.c53_lower_bound` and `Constant53.c53_upper_bound`, are adapted from [Formal Conjectures PR #9075](https://github.com/google-deepmind/formal-conjectures/pull/9075) (reference commit `5073b51bc77aecad714ec80d65910db1a14c2616`), licensed under the [Apache License, Version 2.0](LICENSES/Apache-2.0.txt). The inherited MIT header inside `DavenportC53/Statement.lean` is left unchanged to preserve the verified Lean source tree; the Apache-2.0 license and this notice govern the adapted definitions and statements.

Changes relative to PR #9075: `Challenge.lean` and `DavenportC53/Statement.lean` import Mathlib modules directly in place of `FormalConjecturesUtil`, omit upstream attributes and the open exact-value problem, use an explicit `NeZero n` proof term inside `normalizedDavenport` so exported auxiliary declarations stay identical across both files, and add the two stronger upper-bound statements `Constant53.c53_le_229_div_71` and `Constant53.c53_lt_461_div_142`.
