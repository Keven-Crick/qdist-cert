-- Copyright 2026 Keven Crick. SPDX-License-Identifier: Apache-2.0
-- qdist-cert v2: soundness of the branch-and-bound pruning rules (CERT-SPEC section 7, obligation O6).
-- Pure Init (Lean 4.37.0), no Mathlib. Every rule of the search is proved here; the remaining premises
-- are explicit hypotheses of the theorems (README: A1 CompSound, A2 StabPerm, A3 the Model fields).
import Init
set_option autoImplicit false
namespace QBnb

/-- number of list elements satisfying a Boolean predicate (own definition, no library lemmas needed) -/
def cnt (q : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: L => (if q x = true then 1 else 0) + cnt q L

/-- An abstract instance of the search. `Op` is a (site, label) pair; `eff o c` is its syndrome
contribution at check `c`, read modulo `p`. The three proof fields are per-instance obligations that
the C++ engine meets by construction (README, A3). -/
structure Model (Op : Type) where
  p : Nat
  m : Nat
  ops : List Op
  site : Op → Nat
  eff : Op → Nat → Nat
  maxw : Nat
  maxw_ok : ∀ o, o ∈ ops → cnt (fun c => decide (eff o c % p ≠ 0)) (List.range m) ≤ maxw
  pack : (Nat → Nat) → List Nat
  pack_ok : ∀ s, (∀ c, c ∈ pack s → c < m ∧ s c % p ≠ 0) ∧
    (pack s).Pairwise (fun a b => ∀ o, o ∈ ops → ¬ (eff o a % p ≠ 0 ∧ eff o b % p ≠ 0))
  choose : (Nat → Nat) → List Nat → List Op → Nat
  choose_ok : ∀ s used blk, (∃ c, c < m ∧ s c % p ≠ 0) →
    choose s used blk < m ∧ s (choose s used blk) % p ≠ 0

variable {Op : Type} [DecidableEq Op]

/-- total syndrome contribution of a list of ops at check `c` -/
def tot (M : Model Op) : List Op → Nat → Nat
  | [], _ => 0
  | o :: xs, c => M.eff o c + tot M xs c

/-- remove the leftmost occurrence -/
def del (a : Op) : List Op → List Op
  | [] => []
  | x :: xs => if x = a then xs else x :: del a xs

def violated (M : Model Op) (s : Nat → Nat) : Bool := decide (∃ c, c < M.m ∧ s c % M.p ≠ 0)

def viol (M : Model Op) (s : Nat → Nat) : Nat := cnt (fun c => decide (s c % M.p ≠ 0)) (List.range M.m)

def applyOp (M : Model Op) (s : Nat → Nat) (o : Op) : Nat → Nat := fun c => s c + M.eff o c

def eligible (M : Model Op) (_s : Nat → Nat) (used : List Nat) (blk : List Op) (ck : Nat) : List Op :=
  M.ops.filter (fun o => decide (M.eff o ck % M.p ≠ 0 ∧ M.site o ∉ used ∧ o ∉ blk))

/-- popcount bound and packing bound with budget `l` (C++: `left - 1`) -/
def admissible (M : Model Op) (s : Nat → Nat) (l : Nat) : Bool :=
  decide (viol M s ≤ M.maxw * l) && decide ((M.pack s).length ≤ l)

/-- the sibling loop: each branch blocks the ops tried before it -/
def branch (f : List Op → Op → Bool) : List Op → List Op → Bool
  | [], _ => true
  | o :: E, blk => f blk o && branch f E (o :: blk)

/-- The search (CERT-SPEC 5.3); `true` = excluded. At a zero syndrome it returns `stab cur` (the C++
engine reports a logical when `cur` is not in S); at `l ≤ 2` it defers to the completion oracle `comp`
(the B2 table). -/
def search (M : Model Op) (stab : List Op → Bool) (comp : (Nat → Nat) → List Op → Nat → Bool) :
    Nat → (Nat → Nat) → List Nat → List Op → List Op → Bool
  | 0, s, _, _, cur => if violated M s then comp s cur 0 else stab cur
  | 1, s, _, _, cur => if violated M s then comp s cur 1 else stab cur
  | 2, s, _, _, cur => if violated M s then comp s cur 2 else stab cur
  | l + 3, s, used, blk, cur =>
    if violated M s then
      branch (fun b o => if admissible M (applyOp M s o) (l + 2) then
          search M stab comp (l + 2) (applyOp M s o) (M.site o :: used) b (o :: cur) else true)
        (eligible M s used blk (M.choose s used blk)) blk
    else stab cur

/-- `xs` completes the state: fresh ops on unused sites, not blocked, distinct sites, zero syndrome -/
def Completes (M : Model Op) (s : Nat → Nat) (used : List Nat) (blk : List Op) (xs : List Op) : Prop :=
  (∀ o, o ∈ xs → o ∈ M.ops ∧ M.site o ∉ used ∧ o ∉ blk) ∧
  xs.Pairwise (fun a b => M.site a ≠ M.site b) ∧
  ∀ c, c < M.m → (s c + tot M xs c) % M.p = 0

/-- no proper sub-collection of `xs` (the empty one included) already cancels the syndrome -/
def Irreducible (M : Model Op) (s : Nat → Nat) (xs : List Op) : Prop :=
  ∀ ys : List Op, ys.Pairwise (fun a b => a ≠ b) → (∀ o, o ∈ ys → o ∈ xs) → ys.length < xs.length →
    ¬ (∀ c, c < M.m → (s c + tot M ys c) % M.p = 0)

/-- A1: the completion oracle is sound (the B2 argument, CERT-SPEC 5.1) -/
def CompSound (M : Model Op) (stab : List Op → Bool) (comp : (Nat → Nat) → List Op → Nat → Bool) : Prop :=
  ∀ s cur l used blk, l ≤ 2 → comp s cur l = true →
    ∀ xs, Completes M s used blk xs → xs.length ≤ l → stab (xs ++ cur) = true

/-- A2: stabilizer membership depends only on the multiset of ops -/
def StabPerm (stab : List Op → Bool) : Prop := ∀ a b : List Op, a.Perm b → stab a = stab b

/-! ### Arithmetic lemmas -/

omit [DecidableEq Op] in
theorem tot_mod_zero (M : Model Op) (c : Nat) :
    ∀ xs : List Op, (∀ o, o ∈ xs → M.eff o c % M.p = 0) → tot M xs c % M.p = 0
  | [], _ => by simp [tot]
  | o :: xs, h => by
    have h1 := h o (List.mem_cons_self ..)
    have h2 := tot_mod_zero M c xs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    show (M.eff o c + tot M xs c) % M.p = 0
    rw [Nat.add_mod, h1, h2]
    simp

omit [DecidableEq Op] in
/-- R1 (branching): a violated check must be hit by some op of any completion -/
theorem exists_hit (M : Model Op) (s : Nat → Nat) (c : Nat) (xs : List Op)
    (hs : s c % M.p ≠ 0) (h : (s c + tot M xs c) % M.p = 0) : ∃ o, o ∈ xs ∧ M.eff o c % M.p ≠ 0 := by
  refine Classical.byContradiction (fun hne => ?_)
  have hall : ∀ o, o ∈ xs → M.eff o c % M.p = 0 := by
    intro o ho
    exact Classical.byContradiction (fun h1 => hne ⟨o, ho, h1⟩)
  have ht := tot_mod_zero M c xs hall
  apply hs
  rw [Nat.add_mod, ht, Nat.add_zero, Nat.mod_mod] at h
  exact h

/-! ### Lemmas on `del` (own proofs) -/

theorem del_cons_pos {a y : Op} (ys : List Op) (h : y = a) : del a (y :: ys) = ys := by simp [del, h]

theorem del_cons_neg {a y : Op} (ys : List Op) (h : ¬ y = a) : del a (y :: ys) = y :: del a ys := by simp [del, h]

theorem mem_of_mem_del (a x : Op) : ∀ l : List Op, x ∈ del a l → x ∈ l
  | [], h => by simp [del] at h
  | y :: ys, h => by
    by_cases hy : y = a
    · rw [del_cons_pos ys hy] at h
      exact List.mem_cons_of_mem _ h
    · rw [del_cons_neg ys hy] at h
      rcases List.mem_cons.mp h with e | e
      · rw [e]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_of_mem_del a x ys e)

theorem mem_del_of_ne (a x : Op) : ∀ l : List Op, x ∈ l → x ≠ a → x ∈ del a l
  | [], h, _ => by simp at h
  | y :: ys, h, hne => by
    by_cases hy : y = a
    · rw [del_cons_pos ys hy]
      rcases List.mem_cons.mp h with e | e
      · exact absurd (e.trans hy) hne
      · exact e
    · rw [del_cons_neg ys hy]
      rcases List.mem_cons.mp h with e | e
      · rw [e]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_del_of_ne a x ys e hne)

omit [DecidableEq Op] in
theorem mem_tail_of_ne {a y : Op} {ys : List Op} (h : a ∈ y :: ys) (hy : ¬ y = a) : a ∈ ys := by
  rcases List.mem_cons.mp h with e | e
  · exact absurd e.symm hy
  · exact e

theorem length_del (a : Op) : ∀ l : List Op, a ∈ l → (del a l).length + 1 = l.length
  | [], h => by simp at h
  | y :: ys, h => by
    by_cases hy : y = a
    · rw [del_cons_pos ys hy]; simp
    · rw [del_cons_neg ys hy]
      have ih := length_del a ys (mem_tail_of_ne h hy)
      simp only [List.length_cons]
      omega

theorem tot_del (M : Model Op) (c : Nat) (a : Op) : ∀ l : List Op, a ∈ l →
    tot M l c = M.eff a c + tot M (del a l) c
  | [], h => by simp at h
  | y :: ys, h => by
    by_cases hy : y = a
    · rw [del_cons_pos ys hy]
      subst hy
      rfl
    · rw [del_cons_neg ys hy]
      have ih := tot_del M c a ys (mem_tail_of_ne h hy)
      show M.eff y c + tot M ys c = M.eff a c + (M.eff y c + tot M (del a ys) c)
      omega

theorem pairwise_del {R : Op → Op → Prop} (a : Op) : ∀ l : List Op, l.Pairwise R → (del a l).Pairwise R
  | [], _ => by simp [del]
  | y :: ys, h => by
    rw [List.pairwise_cons] at h
    by_cases hy : y = a
    · rw [del_cons_pos ys hy]; exact h.2
    · rw [del_cons_neg ys hy, List.pairwise_cons]
      exact ⟨fun x hx => h.1 x (mem_of_mem_del a x ys hx), pairwise_del a ys h.2⟩

/-- members left after deleting `a` sit on sites different from `a`'s (sites pairwise distinct) -/
theorem site_ne_of_mem_del (M : Model Op) (a x : Op) : ∀ l : List Op,
    l.Pairwise (fun u v => M.site u ≠ M.site v) → a ∈ l → x ∈ del a l → M.site x ≠ M.site a
  | [], _, h, _ => by simp at h
  | y :: ys, hp, ha, hx => by
    rw [List.pairwise_cons] at hp
    by_cases hy : y = a
    · rw [del_cons_pos ys hy] at hx
      have := hp.1 x hx
      rw [hy] at this
      exact fun e => this e.symm
    · rw [del_cons_neg ys hy] at hx
      have hays := mem_tail_of_ne ha hy
      rcases List.mem_cons.mp hx with e | e
      · rw [e]; exact hp.1 a hays
      · exact site_ne_of_mem_del M a x ys hp.2 hays e

omit [DecidableEq Op] in
theorem perm_middle2 (a : Op) : ∀ (l t : List Op), (l ++ a :: t).Perm (a :: (l ++ t))
  | [], _ => List.Perm.refl _
  | x :: l, t => (List.Perm.cons x (perm_middle2 a l t)).trans (List.Perm.swap a x (l ++ t))

theorem perm_del_append (a : Op) (t : List Op) : ∀ l : List Op, a ∈ l → (l ++ t).Perm (a :: (del a l ++ t))
  | [], h => by simp at h
  | y :: ys, h => by
    by_cases hy : y = a
    · rw [del_cons_pos ys hy, hy]
      exact List.Perm.refl _
    · rw [del_cons_neg ys hy]
      exact (List.Perm.cons y (perm_del_append a t ys (mem_tail_of_ne h hy))).trans
        (List.Perm.swap a y (del a ys ++ t))

/-! ### Sibling loop -/

omit [DecidableEq Op] in
/-- R4 (siblings): an accepted sibling loop accepts every branch with the blocked list it was given -/
theorem branch_mem (f : List Op → Op → Bool) :
    ∀ (pre : List Op) (o : Op) (post blk : List Op), branch f (pre ++ o :: post) blk = true →
      f (pre.reverse ++ blk) o = true
  | [], o, post, blk, h => by
    simp only [List.nil_append, branch, Bool.and_eq_true] at h
    simpa using h.1
  | x :: pre, o, post, blk, h => by
    simp only [List.cons_append, branch, Bool.and_eq_true] at h
    have := branch_mem f pre o post (x :: blk) h.2
    simpa [List.reverse_cons, List.append_assoc] using this

/-- the leftmost element of `E` that lies in `xs` -/
theorem leftmost_hit (xs : List Op) : ∀ (E : List Op) (o : Op), o ∈ E → o ∈ xs →
    ∃ pre a post, E = pre ++ a :: post ∧ a ∈ xs ∧ ∀ y, y ∈ pre → y ∉ xs
  | [], o, h, _ => by simp at h
  | e :: E, o, h, ho => by
    by_cases he : e ∈ xs
    · exact ⟨[], e, E, by simp, he, by simp⟩
    · have hoE : o ∈ E := by
        rcases List.mem_cons.mp h with h | h
        · rw [h] at ho; exact absurd ho he
        · exact h
      obtain ⟨pre, a, post, hE, ha, hpre⟩ := leftmost_hit xs E o hoE ho
      refine ⟨e :: pre, a, post, by simp [hE], ha, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with hy | hy
      · rw [hy]; exact he
      · exact hpre y hy

/-! ### Counting lemmas for the two pruning bounds -/

theorem cnt_or (q a b : Nat → Bool) (hq : ∀ c, q c = (a c || b c)) :
    ∀ L : List Nat, cnt q L ≤ cnt a L + cnt b L
  | [] => Nat.le_refl 0
  | x :: L => by
    have ih := cnt_or q a b hq L
    simp only [cnt, hq x]
    cases a x <;> cases b x <;> simp <;> omega

theorem cnt_mono (a b : Nat → Bool) : ∀ L : List Nat, (∀ x, x ∈ L → a x = true → b x = true) →
    cnt a L ≤ cnt b L
  | [], _ => Nat.le_refl 0
  | x :: L, h => by
    have ih := cnt_mono a b L (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self ..)
    simp only [cnt]
    cases ha : a x <;> cases hb : b x
    · simp; omega
    · simp; omega
    · have := hx ha
      rw [hb] at this
      exact absurd this (by decide)
    · simp; omega

/-- the checks hit by at least one op of `xs` -/
def hitBy (M : Model Op) (xs : List Op) (c : Nat) : Bool := xs.any (fun o => decide (M.eff o c % M.p ≠ 0))

omit [DecidableEq Op] in
theorem cnt_hitBy (M : Model Op) (L : List Nat) : ∀ xs : List Op,
    (∀ o, o ∈ xs → cnt (fun c => decide (M.eff o c % M.p ≠ 0)) L ≤ M.maxw) →
    cnt (hitBy M xs) L ≤ M.maxw * xs.length
  | [], _ => by
    have : ∀ L' : List Nat, cnt (hitBy M ([] : List Op)) L' = 0 := by
      intro L'
      induction L' with
      | nil => rfl
      | cons y L' ih => simp [cnt, hitBy, ih]
    simp [this]
  | o :: xs, h => by
    have h1 := h o (List.mem_cons_self ..)
    have ih := cnt_hitBy M L xs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hsplit := cnt_or (hitBy M (o :: xs)) (fun c => decide (M.eff o c % M.p ≠ 0)) (hitBy M xs)
      (by intro c; simp [hitBy]) L
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

omit [DecidableEq Op] in
/-- R2 (popcount bound): a completion needs at least viol / maxw more ops -/
theorem popcount_bound (M : Model Op) (s : Nat → Nat) (xs : List Op)
    (hops : ∀ o, o ∈ xs → o ∈ M.ops) (hc : ∀ c, c < M.m → (s c + tot M xs c) % M.p = 0) :
    viol M s ≤ M.maxw * xs.length := by
  have hmono := cnt_mono (fun c => decide (s c % M.p ≠ 0)) (hitBy M xs) (List.range M.m) (by
    intro c hc' hv
    have hlt : c < M.m := List.mem_range.mp hc'
    have hv' : s c % M.p ≠ 0 := by simpa using hv
    obtain ⟨o, ho, hne⟩ := exists_hit M s c xs hv' (hc c hlt)
    simp only [hitBy, List.any_eq_true]
    exact ⟨o, ho, by simpa using hne⟩)
  have hw := cnt_hitBy M (List.range M.m) xs (fun o ho => M.maxw_ok o (hops o ho))
  show cnt (fun c => decide (s c % M.p ≠ 0)) (List.range M.m) ≤ M.maxw * xs.length
  omega

/-- R3 (packing bound): pairwise non-adjacent checks, each hit by some op of `xs`, need distinct ops -/
theorem packing_bound (M : Model Op) : ∀ (K : List Nat) (xs : List Op),
    (∀ o, o ∈ xs → o ∈ M.ops) → (∀ c, c ∈ K → ∃ o, o ∈ xs ∧ M.eff o c % M.p ≠ 0) →
    K.Pairwise (fun a b => ∀ o, o ∈ M.ops → ¬ (M.eff o a % M.p ≠ 0 ∧ M.eff o b % M.p ≠ 0)) →
    K.length ≤ xs.length
  | [], _, _, _, _ => by simp
  | c :: K, xs, hops, hcov, hpw => by
    rw [List.pairwise_cons] at hpw
    obtain ⟨o, ho, hne⟩ := hcov c (List.mem_cons_self ..)
    have hrest : ∀ c', c' ∈ K → ∃ o', o' ∈ del o xs ∧ M.eff o' c' % M.p ≠ 0 := by
      intro c' hc'
      obtain ⟨o', ho', hne'⟩ := hcov c' (List.mem_cons_of_mem _ hc')
      have hneq : o' ≠ o := by
        intro e
        rw [e] at hne'
        exact hpw.1 c' hc' o (hops o ho) ⟨hne, hne'⟩
      exact ⟨o', mem_del_of_ne o o' xs ho' hneq, hne'⟩
    have ih := packing_bound M K (del o xs) (fun x hx => hops x (mem_of_mem_del o x xs hx)) hrest hpw.2
    have hl := length_del o xs ho
    simp only [List.length_cons]
    omega

/-! ### Main theorem -/

omit [DecidableEq Op] in
theorem zero_case (M : Model Op) (stab : List Op → Bool) (s : Nat → Nat) (cur xs : List Op)
    (hz : violated M s = false) (hi : Irreducible M s xs) (hs : stab cur = true) : stab (xs ++ cur) = true := by
  cases xs with
  | nil => simpa using hs
  | cons x xs' =>
    exfalso
    have hz' : ∀ c, c < M.m → s c % M.p = 0 := by
      intro c hc
      refine Classical.byContradiction (fun hne => ?_)
      have : violated M s = true := by
        unfold violated
        exact decide_eq_true ⟨c, hc, hne⟩
      rw [hz] at this
      exact absurd this (by decide)
    apply hi [] List.Pairwise.nil (by intro o ho; simp at ho) (by simp)
    intro c hc
    show (s c + 0) % M.p = 0
    rw [Nat.add_zero]
    exact hz' c hc

omit [DecidableEq Op] in
theorem small_case (M : Model Op) (stab : List Op → Bool) (comp : (Nat → Nat) → List Op → Nat → Bool)
    (hcomp : CompSound M stab comp) (l : Nat) (hl2 : l ≤ 2) (s : Nat → Nat) (used : List Nat)
    (blk cur : List Op) (h : (if violated M s then comp s cur l else stab cur) = true) :
    ∀ xs, Completes M s used blk xs → xs.length ≤ l → Irreducible M s xs → stab (xs ++ cur) = true := by
  intro xs hc hl hi
  cases hv : violated M s
  · rw [hv] at h
    exact zero_case M stab s cur xs hv hi (by simpa using h)
  · rw [hv] at h
    exact hcomp s cur l used blk hl2 (by simpa using h) xs hc hl

/-- **Soundness of the pruning rules.** If the search excludes a state, every irreducible completion
whose length is within the budget is a stabilizer, so no logical is missed. Premises: A1 `CompSound`,
A2 `StabPerm`, and the A3 fields of `Model`. -/
theorem search_sound (M : Model Op) (stab : List Op → Bool) (comp : (Nat → Nat) → List Op → Nat → Bool)
    (hperm : StabPerm stab) (hcomp : CompSound M stab comp) :
    ∀ (l : Nat) (s : Nat → Nat) (used : List Nat) (blk cur : List Op), search M stab comp l s used blk cur = true →
      ∀ xs, Completes M s used blk xs → xs.length ≤ l → Irreducible M s xs → stab (xs ++ cur) = true
  | 0, s, used, blk, cur, h => small_case M stab comp hcomp 0 (by decide) s used blk cur (by simpa [search] using h)
  | 1, s, used, blk, cur, h => small_case M stab comp hcomp 1 (by decide) s used blk cur (by simpa [search] using h)
  | 2, s, used, blk, cur, h => small_case M stab comp hcomp 2 (by decide) s used blk cur (by simpa [search] using h)
  | l + 3, s, used, blk, cur, h => by
    intro xs hc hl hi
    unfold Completes at hc
    obtain ⟨hcm, hcp, hcz⟩ := hc
    cases hv : violated M s
    · have h' : stab cur = true := by simpa [search, hv] using h
      exact zero_case M stab s cur xs hv hi h'
    · have h' : branch (fun b o => if admissible M (applyOp M s o) (l + 2) then
            search M stab comp (l + 2) (applyOp M s o) (M.site o :: used) b (o :: cur) else true)
            (eligible M s used blk (M.choose s used blk)) blk = true := by
        have e : search M stab comp (l + 3) s used blk cur = (if violated M s then
            branch (fun b o => if admissible M (applyOp M s o) (l + 2) then
              search M stab comp (l + 2) (applyOp M s o) (M.site o :: used) b (o :: cur) else true)
              (eligible M s used blk (M.choose s used blk)) blk
            else stab cur) := by simp only [search]
        rw [e, hv] at h
        simp only [↓reduceIte] at h
        exact h
      have hex : ∃ c, c < M.m ∧ s c % M.p ≠ 0 := by
        unfold violated at hv
        exact of_decide_eq_true hv
      obtain ⟨hck, hsck⟩ := M.choose_ok s used blk hex
      obtain ⟨o, ho, hne⟩ := exists_hit M s _ xs hsck (hcz _ hck)
      have hoE : o ∈ eligible M s used blk (M.choose s used blk) := by
        unfold eligible
        rw [List.mem_filter]
        exact ⟨(hcm o ho).1, decide_eq_true ⟨hne, (hcm o ho).2.1, (hcm o ho).2.2⟩⟩
      obtain ⟨pre, a, post, hE, ha, hpre⟩ := leftmost_hit xs _ o hoE ho
      rw [hE] at h'
      have hf := branch_mem _ pre a post blk h'
      have hlen := length_del a xs ha
      have hc' : ∀ c, c < M.m → (applyOp M s a c + tot M (del a xs) c) % M.p = 0 := by
        intro c hcm'
        have := hcz c hcm'
        rw [tot_del M c a xs ha] at this
        show (s c + M.eff a c + tot M (del a xs) c) % M.p = 0
        rw [Nat.add_assoc]
        exact this
      have hops' : ∀ x, x ∈ del a xs → x ∈ M.ops := fun x hx => (hcm x (mem_of_mem_del a x xs hx)).1
      have hadm : admissible M (applyOp M s a) (l + 2) = true := by
        unfold admissible
        rw [Bool.and_eq_true]
        constructor
        · apply decide_eq_true
          have := popcount_bound M (applyOp M s a) (del a xs) hops' hc'
          have hmul : M.maxw * (del a xs).length ≤ M.maxw * (l + 2) := Nat.mul_le_mul_left _ (by omega)
          omega
        · apply decide_eq_true
          have hpk := M.pack_ok (applyOp M s a)
          have := packing_bound M (M.pack (applyOp M s a)) (del a xs) hops' (by
            intro c hcK
            obtain ⟨hcm2, hcv⟩ := hpk.1 c hcK
            exact exists_hit M (applyOp M s a) c (del a xs) hcv (hc' c hcm2)) hpk.2
          omega
      have hf' : search M stab comp (l + 2) (applyOp M s a) (M.site a :: used) (pre.reverse ++ blk) (a :: cur) = true := by
        have e2 : (fun b o => if admissible M (applyOp M s o) (l + 2) then
            search M stab comp (l + 2) (applyOp M s o) (M.site o :: used) b (o :: cur) else true)
            (pre.reverse ++ blk) a =
            search M stab comp (l + 2) (applyOp M s a) (M.site a :: used) (pre.reverse ++ blk) (a :: cur) := by
          show (if admissible M (applyOp M s a) (l + 2) = true then _ else true) = _
          simp only [hadm, ↓reduceIte]
        rw [← e2]
        exact hf
      have hcomp' : Completes M (applyOp M s a) (M.site a :: used) (pre.reverse ++ blk) (del a xs) := by
        refine And.intro ?_ (And.intro (pairwise_del a xs hcp) hc')
        intro x hx
        have hxs := mem_of_mem_del a x xs hx
        refine And.intro (hcm x hxs).1 (And.intro ?_ ?_)
        · intro hmem
          rcases List.mem_cons.mp hmem with e | e
          · exact site_ne_of_mem_del M a x xs hcp ha hx e
          · exact (hcm x hxs).2.1 e
        · intro hmem
          rcases List.mem_append.mp hmem with e | e
          · exact hpre x (List.mem_reverse.mp e) hxs
          · exact (hcm x hxs).2.2 e
      have hirr' : Irreducible M (applyOp M s a) (del a xs) := by
        intro ys hnd hsub hlt hcan
        apply hi (a :: ys)
        · rw [List.pairwise_cons]
          refine And.intro (fun y hy e => ?_) hnd
          have hyd := hsub y hy
          rw [← e] at hyd
          exact site_ne_of_mem_del M a a xs hcp ha hyd rfl
        · intro y hy
          rcases List.mem_cons.mp hy with e | e
          · rw [e]; exact ha
          · exact mem_of_mem_del a y xs (hsub y e)
        · show ys.length + 1 < xs.length
          omega
        · intro c hcm2
          have := hcan c hcm2
          show (s c + (M.eff a c + tot M ys c)) % M.p = 0
          rw [← Nat.add_assoc]
          exact this
      have hrec := search_sound M stab comp hperm hcomp (l + 2) (applyOp M s a) (M.site a :: used)
        (pre.reverse ++ blk) (a :: cur) hf' (del a xs) hcomp' (by omega) hirr'
      have hp : (del a xs ++ a :: cur).Perm (xs ++ cur) :=
        (perm_middle2 a (del a xs) cur).trans (perm_del_append a cur xs ha).symm
      rw [← hperm _ _ hp]
      exact hrec

end QBnb
