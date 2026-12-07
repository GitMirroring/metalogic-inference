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


theory G. — Gentzen sequent theory, Kleene, p. 442ff.

[— The Gentzen sequent postulates formulated here are in fact metatheorems
in standard logic. The notation 𝑨₀, … → 𝑩₀, … in Kleene's book is here translated
into 𝑨₀, … ⊢ 𝑩₀ ∨ … ≡ 𝑨 ⊢ ⋁𝑩, writing 𝑨 ≔ 𝑨₀, … and 𝑩 ≔ 𝑩₀ ∨ …, and
provability ⊢ of first order logic is replaced by proof translation
⊩ of second order logic (cf. the Deduction Theorem).
—]

  formal system.
    formula sequence 𝜞, 𝜟, 𝜣, 𝜦 formula 𝑨, 𝑩, 𝑪, 𝑫 object 𝒕 object °𝒃, °𝒙.

  — →⇒. 𝑨, 𝜞 → 𝜣, 𝑩 ⊢ 𝜞 → 𝜣, 𝑨 ⇒ 𝑩
  postulate “→⇒”. 𝑨, 𝜞 ⊢ ⋁𝜣 ∨ 𝑩 ⊩ 𝜞 ⊢ ⋁𝜣 ∨ 𝑨 ⇒ 𝑩.
  —proof. 𝑨, 𝜞 ⊢ ⋁𝜣 ∨ 𝑩 ⊩ 𝜞 ⊢ 𝑨 ⇒ (⋁𝜣 ∨ 𝑩) ≡ ⋁𝜣 ∨ 𝑨 ⇒ 𝑩

  — ⇒→. 𝜟 → 𝜦, 𝑨; 𝑩, 𝜞 → 𝜣 ⊢ 𝑨 ⇒ 𝑩, 𝜟, 𝜞 → 𝜦, 𝜣
  postulate “⇒→”. 𝜟 ⊢ ⋁𝜦 ∨ 𝑨; 𝑩, 𝜞 ⊢ ⋁𝜣 ⊩ 𝑨 ⇒ 𝑩, 𝜟, 𝜞 ⊢ ⋁𝜦 ∨ ⋁𝜣.

  — →∧. 𝜞 → 𝜣, 𝑨; 𝜞 → 𝜣, 𝑩 ⊢ 𝜞 → 𝜣, 𝑨 ∧ 𝑩.
  postulate “→∧”. 𝜞 ⊢ ⋁𝜣 ∨ 𝑨; 𝜞 ⊢ ⋁𝜣 ∨ 𝑩 ⊩ 𝜞 ⊢ ⋁𝜣 ∨ 𝑨 ∧ 𝑩.

  — ∧→. 𝑨, 𝜞 → 𝜣 ⊢ 𝑨 ∧ 𝑩, 𝜞 → 𝜣; 𝑩, 𝜞 → 𝜣 ⊢ 𝑨 ∧ 𝑩, 𝜞 → 𝜣.
  postulate “∧→a”. 𝑨, 𝜞 ⊢ ⋁𝜣 ⊩ 𝑨 ∧ 𝑩, 𝜞 ⊢ ⋁𝜣.
  postulate “∧→b”. 𝑩, 𝜞 ⊢ ⋁𝜣 ⊩ 𝑨 ∧ 𝑩, 𝜞 ⊢ ⋁𝜣.

  — →∨. 𝜞 → 𝜣, 𝑨 ⊢ 𝜞 → 𝜣, 𝑨 ∨ 𝑩; 𝜞 → 𝜣, 𝑩 ⊢ 𝜞 → 𝜣, 𝑨 ∨ 𝑩.
  postulate “→∨a”. 𝜞 ⊢ ⋁𝜣 ∨ 𝑨 ⊩ 𝜞 ⊢ ⋁𝜣 ∨ 𝑨 ∨ 𝑩.
  postulate “→∨b”. 𝜞 ⊢ ⋁𝜣 ∨ 𝑩 ⊩ 𝜞 ⊢ ⋁𝜣 ∨ 𝑨 ∨ 𝑩.

  — ∨→. 𝑨, 𝜞 → 𝜣; 𝑩, 𝜞 → 𝜣 ⊢ 𝑨 ∨ 𝑩, 𝜞 → 𝜣.
  postulate “∨→”. 𝑨, 𝜞 ⊢ ⋁𝜣; 𝑩, 𝜞 ⊢ ⋁𝜣 ⊩ 𝑨 ∨ 𝑩, 𝜞 ⊢ ⋁𝜣.

  — →¬. 𝑨, 𝜞 → 𝜣 ⊢ 𝜞 → 𝜣, ¬𝑨.
  postulate “→¬”. 𝑨, 𝜞 ⊢ ⋁𝜣 ⊩ 𝜞 ⊢ ⋁𝜣 ∨ ¬𝑨.

  — ¬→. 𝜞 → 𝜣, 𝑨 ⊢ ¬𝑨, 𝜞 → 𝜣.
  postulate “¬→”. 𝜞 ⊢ ⋁𝜣 ∨ 𝑨 ⊩ ¬𝑨, 𝜞 ⊢ ⋁𝜣.

  — →∀. 𝜞 → 𝜣, 𝑨(𝒃) ⊢ 𝜞 → 𝜣, ∀𝒙 𝑨(𝒙), 𝒃 free for 𝒙 in 𝑨.
  postulate “→∀”. 𝒙 not free in 𝜞; 𝒙 not free in 𝜣; 𝒙 not free in 𝑨;
    𝜞 ⊢ ⋁𝜣 ∨ 𝑨[𝒙 ⤇ 𝒃] ⊩ 𝜞 ⊢ ⋁𝜣 ∨ ∀𝒙 𝑨. — if 𝒃 ∉ free 𝜞, 𝜣, 𝑨
  [— proof. 𝜞 ⊢ ⋁𝜣 ∨ 𝑨[𝒙 ⤇ 𝒃]
    ⊢⁽𝒃⁾ ∀𝒃 ⋁𝜣 ∨ 𝑨 if 𝒃 ∉ free 𝑨
     ≡ ⋁𝜣 ∨ ∀𝒙 𝑨 if 𝒃 ∉ free 𝜣
    Gives 𝜞 ⊢⁽𝒃⁾ ⋁𝜣 ∨ ∀𝒙 𝑨 ≡ 𝜞 ⊢⁽𝒃⁾ ⋁𝜣 ∨ ∀𝒙 𝑨 if 𝒃 ∉ free 𝜞.
  —]

  — ∀→. 𝑨(𝒕), 𝜞 → 𝜣 ⊢ ∀𝒙 𝑨(𝒙), 𝜞 → 𝜣.
  postulate “∀→”. 𝑨[𝒙 ⤇ 𝒕], 𝜞 ⊢ ⋁𝜣 ⊩ ∀𝒙 𝑨, 𝜞 ⊢ ⋁𝜣.

  — →∃. 𝜞 → 𝜣, 𝑨(𝒕) ⊢ 𝜞 → 𝜣, ∃𝒙 𝑨(𝒙).
  postulate “→∃”. 𝜞 ⊢ ⋁𝜣 ∨ 𝑨[𝒙 ⤇ 𝒕] ⊩ 𝜞 ⊢ ⋁𝜣 ∨ ∃𝒙 𝑨.

  — ∃→. 𝑨(𝒃), 𝜞 → 𝜣 ⊢ ∃𝒙 𝑨(𝒙), 𝜞 → 𝜣.
  postulate “∃→”. 𝒙 not free in 𝜞; 𝒙 not free in 𝜣; 𝒙 not free in 𝑨;
    𝑨[𝒙 ⤇ 𝒃], 𝜞 ⊢ ⋁𝜣 ⊩ ∃𝒙 𝑨, 𝜞 ⊢ ⋁𝜣.

  end formal system.

end theory G.

