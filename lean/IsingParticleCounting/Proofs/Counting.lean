-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# The sorted list of a finite set of numbers with multiplicities

`M` is a finite set of real numbers, `w m` the multiplicity of `m`. The `j`th number in the sorted list is the smallest `m` with
at least `j` entries at most `m`. Sums over the list are sums over `M` with the weights `w`.
-/

namespace IsingParticleCounting

open Finset

section
variable (M : Finset ℝ) (w : ℝ → ℕ)

/-- The number of entries at most `x`. -/
noncomputable def cumul (x : ℝ) : ℕ := ∑ m ∈ M with m ≤ x, w m

/-- The number of entries below `x`. -/
noncomputable def cumulLt (x : ℝ) : ℕ := ∑ m ∈ M with m < x, w m

/-- The `j`th entry of the sorted list, `j ≥ 1`. -/
noncomputable def nthEntry (j : ℕ) : ℝ := sInf {m : ℝ | m ∈ M ∧ j ≤ cumul M w m}

variable {M w}

theorem cumul_mono {x y : ℝ} (h : x ≤ y) : cumul M w x ≤ cumul M w y :=
  sum_le_sum_of_subset fun m hm => by
    simp only [mem_filter] at hm ⊢
    exact ⟨hm.1, hm.2.trans h⟩

theorem cumul_eq_add {m : ℝ} (hm : m ∈ M) : cumul M w m = cumulLt M w m + w m := by
  unfold cumul cumulLt
  have : M.filter (· ≤ m) = insert m (M.filter (· < m)) := by
    ext x
    simp only [mem_filter, mem_insert, le_iff_lt_or_eq]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl h2
    · rintro (h | h)
      · exact ⟨h ▸ hm, Or.inr h⟩
      · exact ⟨h.1, Or.inl h.2⟩
  rw [this, sum_insert (by simp), add_comm]

theorem cumul_le_cumulLt {x y : ℝ} (h : x < y) : cumul M w x ≤ cumulLt M w y :=
  sum_le_sum_of_subset fun m hm => by
    simp only [mem_filter] at hm ⊢
    exact ⟨hm.1, hm.2.trans_lt h⟩

theorem cumul_le_total (x : ℝ) : cumul M w x ≤ ∑ m ∈ M, w m :=
  sum_le_sum_of_subset (filter_subset _ _)

theorem exists_entry {j : ℕ} (hj : 1 ≤ j) (hn : j ≤ ∑ m ∈ M, w m) : {m : ℝ | m ∈ M ∧ j ≤ cumul M w m}.Nonempty := by
  have hne : M.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hn
    omega
  refine ⟨M.max' hne, M.max'_mem hne, hn.trans (le_of_eq ?_)⟩
  unfold cumul
  rw [filter_true_of_mem fun m hm => M.le_max' m hm]

theorem nthEntry_mem {j : ℕ} (hj : 1 ≤ j) (hn : j ≤ ∑ m ∈ M, w m) :
    nthEntry M w j ∈ M ∧ j ≤ cumul M w (nthEntry M w j) := by
  have hfin : {m : ℝ | m ∈ M ∧ j ≤ cumul M w m}.Finite := M.finite_toSet.subset fun m hm => hm.1
  exact (exists_entry hj hn).csInf_mem hfin

theorem nthEntry_le {j : ℕ} {m : ℝ} (hm : m ∈ M) (h : j ≤ cumul M w m) : nthEntry M w j ≤ m := by
  have hfin : {m : ℝ | m ∈ M ∧ j ≤ cumul M w m}.Finite := M.finite_toSet.subset fun m hm => hm.1
  exact csInf_le hfin.bddBelow ⟨hm, h⟩

/-- `m` is the `j`th entry exactly for the `j` with `cumulLt m < j ≤ cumul m`. -/
theorem nthEntry_eq_iff {j : ℕ} (hj : 1 ≤ j) (hn : j ≤ ∑ m ∈ M, w m) {m : ℝ} (hm : m ∈ M) :
    nthEntry M w j = m ↔ cumulLt M w m < j ∧ j ≤ cumul M w m := by
  obtain ⟨h1, h2⟩ := nthEntry_mem hj hn
  constructor
  · rintro rfl
    refine ⟨?_, h2⟩
    by_contra hcon
    push Not at hcon
    by_cases he : (M.filter (· < nthEntry M w j)).Nonempty
    · set m' := (M.filter (· < nthEntry M w j)).max' he with hm'
      have hmem := (M.filter (· < nthEntry M w j)).max'_mem he
      rw [← hm', mem_filter] at hmem
      have hle : cumulLt M w (nthEntry M w j) ≤ cumul M w m' :=
        sum_le_sum_of_subset fun x hx => by
          have := (M.filter (· < nthEntry M w j)).le_max' x hx
          simp only [mem_filter] at hx ⊢
          exact ⟨hx.1, this⟩
      exact absurd (nthEntry_le hmem.1 (hcon.trans hle)) (not_le.mpr hmem.2)
    · rw [not_nonempty_iff_eq_empty] at he
      unfold cumulLt at hcon
      rw [he, sum_empty] at hcon
      omega
  · rintro ⟨h3, h4⟩
    refine le_antisymm (nthEntry_le hm h4) ?_
    by_contra hcon
    push Not at hcon
    exact absurd (h2.trans (cumul_le_cumulLt hcon)) (not_le.mpr h3)

theorem nthEntry_mono {i j : ℕ} (hij : i ≤ j) (hi : 1 ≤ i) (hn : j ≤ ∑ m ∈ M, w m) :
    nthEntry M w i ≤ nthEntry M w j :=
  nthEntry_le (nthEntry_mem (hi.trans hij) hn).1 (hij.trans (nthEntry_mem (hi.trans hij) hn).2)

/-- The number of `j` with the entry `m` is the multiplicity of `m`. -/
theorem card_nthEntry_eq {m : ℝ} (hm : m ∈ M) :
    #{j ∈ Icc 1 (∑ m ∈ M, w m) | nthEntry M w j = m} = w m := by
  have : {j ∈ Icc 1 (∑ m ∈ M, w m) | nthEntry M w j = m} = Ioc (cumulLt M w m) (cumul M w m) := by
    ext j
    simp only [mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact (nthEntry_eq_iff h1 h2 hm).mp h3
    · rintro ⟨h1, h2⟩
      have h3 : 1 ≤ j := by omega
      have h4 := h2.trans (cumul_le_total m)
      exact ⟨⟨h3, h4⟩, (nthEntry_eq_iff h3 h4 hm).mpr ⟨h1, h2⟩⟩
  rw [this, Nat.card_Ioc, cumul_eq_add hm]
  omega

/-- Sums over the sorted list are weighted sums over the set. -/
theorem sum_nthEntry {A : Type*} [AddCommMonoid A] (g : ℝ → A) :
    ∑ j ∈ Icc 1 (∑ m ∈ M, w m), g (nthEntry M w j) = ∑ m ∈ M, w m • g m := by
  rw [← sum_fiberwise_of_maps_to (t := M) (g := nthEntry M w)
    (fun j hj => (nthEntry_mem (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).1)]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_congr rfl (g := fun _ => g m) fun j hj => by rw [(mem_filter.mp hj).2], sum_const, card_nthEntry_eq hm]

end

end IsingParticleCounting
