[— Copyright (C) 2017, 2021-2026 Hans Åberg.

   This file is part of MLI, MetaLogic Inference.

   This program is free software: you can redistribute it and/or modify
   it under the terms of the GNU General Public License as published by
   the Free Software Foundation, either version 3 of the License, or
   (at your option) any later version.

   This program is distributed in the hope that it will be useful,
   but WITHOUT ANY WARRANTY; without even the implied warranty of
   MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
   GNU General Public License for more details.

   You should have received a copy of the GNU General Public License
   along with this program.  If not, see <http://www.gnu.org/licenses/>.  —]


{— level max 100 —}
{— sublevel max 10000 —}
{— unify count max 600000 —}

input std/G.mli


theory TG1.  — Test theory G, Gentzen sequent theory, Kleene, p. 442ff.
  include theory G.

  formal system.

  — Deduction theorem
  postulate DT. formula sequence 𝜞 formula 𝑨, 𝑩.
    𝜞, 𝑨 ⊢ 𝑩 ⊩ 𝜞 ⊢ 𝑨 ⇒ 𝑩.

  — Disjunction implication.
  rule DisImp. formula 𝑨, 𝑩, 𝑪.
    𝑨 ⇒ 𝑩 ∨ 𝑪 ⊢ 𝑩 ∨ (𝑨 ⇒ 𝑪).

  end formal system.

{— thread count 0 —}

{— trace result —}
{— trace unspecializable —}
{— trace variable label —}

  — Proof of the sequent postulate “→⇒”.
  lemma “→⇒proof”. formula sequence 𝜞, 𝜣 formula 𝑨, 𝑩.
    𝑨, 𝜞 ⊢ ⋁𝜣 ∨ 𝑩 ⊩ 𝜞 ⊢ ⋁𝜣 ∨ (𝑨 ⇒ 𝑩)
  proof
    1. 𝜞 ⊢ 𝑨 ⇒ ⋁𝜣 ∨ 𝑩 by premise, DT.
    by 1, DisImp.
  ∎

end theory TG1.

