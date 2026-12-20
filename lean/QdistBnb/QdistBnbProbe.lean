-- Copyright 2026 Keven Crick. SPDX-License-Identifier: Apache-2.0
-- Non-vacuity probe: the Model fields are satisfiable and `search_sound` applies to a concrete instance.
import QdistBnb
set_option autoImplicit false
namespace QBnbProbe
open QBnb

/-- one check, one op that hits it (p = 2) -/
def tiny : Model Nat where
  p := 2
  m := 1
  ops := [0]
  site := fun o => o
  eff := fun _ _ => 1
  maxw := 1
  maxw_ok := by
    intro o _
    exact (by decide : cnt (fun _ => decide ((1 : Nat) % 2 ≠ 0)) (List.range 1) ≤ 1)
  pack := fun _ => []
  pack_ok := by intro s; exact ⟨by intro c hc; simp at hc, List.Pairwise.nil⟩
  choose := fun _ _ _ => 0
  choose_ok := by
    intro s used blk hex
    obtain ⟨c, hc, hs⟩ := hex
    have h1 : c < 1 := hc
    have h0 : c = 0 := by omega
    subst h0
    exact ⟨(by decide : (0 : Nat) < 1), hs⟩

theorem tiny_sound : ∀ (l : Nat) (s : Nat → Nat) (used : List Nat) (blk cur : List Nat),
    search tiny (fun _ => true) (fun _ _ _ => false) l s used blk cur = true →
      ∀ xs, Completes tiny s used blk xs → xs.length ≤ l → Irreducible tiny s xs →
        (fun (_ : List Nat) => true) (xs ++ cur) = true :=
  search_sound tiny (fun _ => true) (fun _ _ _ => false) (fun _ _ _ => rfl)
    (by intro s cur l used blk _ h; simp at h)

end QBnbProbe
