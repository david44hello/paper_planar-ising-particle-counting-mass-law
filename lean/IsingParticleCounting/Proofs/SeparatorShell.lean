-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.LocalMix

@[expose] public section

/-!
# Unions of squares in the lattice and their outer boundaries

`latDist` is the distance of two sites in the maximum norm, in lattice steps. For a finite set `A` of centres and a radius `k`, the
outer vertex boundary of the union of the squares of radius `k` separates this union from its complement. It is the union of at
most `4 |A| (2 (k + 1) / R + 1)` sets, each one in a unit square (`exists_shell_cover`).
-/

namespace IsingParticleCounting

/-- The distance of two sites in the maximum norm, in lattice steps. -/
def latDist (x y : Site) : ℤ := max |x.1 - y.1| |x.2 - y.2|

theorem latDist_nonneg (x y : Site) : 0 ≤ latDist x y := le_max_of_le_left (abs_nonneg _)

theorem siteDist_eq (R : ℕ) (x y : Site) : siteDist R x y = (latDist x y : ℝ) / R := rfl

theorem latDist_le_iff {x y : Site} {k : ℤ} :
    latDist x y ≤ k ↔ (-k ≤ x.1 - y.1 ∧ x.1 - y.1 ≤ k) ∧ -k ≤ x.2 - y.2 ∧ x.2 - y.2 ≤ k := by
  rw [latDist, max_le_iff, abs_le, abs_le]

theorem latDist_self (x : Site) : latDist x x = 0 := by simp [latDist]

theorem latDist_comm (x y : Site) : latDist x y = latDist y x := by
  rw [latDist, latDist, abs_sub_comm x.1, abs_sub_comm x.2]

theorem latDist_triangle (x y z : Site) : latDist x z ≤ latDist x y + latDist y z := by
  have h1 := latDist_le_iff.1 (le_refl (latDist x y))
  have h2 := latDist_le_iff.1 (le_refl (latDist y z))
  rw [latDist_le_iff]
  omega

theorem Adj.latDist_le {x y : Site} (h : Adj x y) : latDist x y ≤ 1 := by
  have h1 := abs_nonneg (x.1 - y.1)
  have h2 := abs_nonneg (x.2 - y.2)
  rw [Adj] at h
  exact max_le (by linarith) (by linarith)

theorem siteDist_comm (R : ℕ) (x y : Site) : siteDist R x y = siteDist R y x := by
  rw [siteDist_eq, siteDist_eq, latDist_comm]

theorem siteDist_self (R : ℕ) (x : Site) : siteDist R x x = 0 := by
  rw [siteDist_eq, latDist_self]; simp

theorem siteDist_triangle (R : ℕ) (x y z : Site) : siteDist R x z ≤ siteDist R x y + siteDist R y z := by
  rw [siteDist_eq, siteDist_eq, siteDist_eq, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast latDist_triangle x y z) (Nat.cast_nonneg R)

/-- Sets at a positive distance are disjoint. -/
theorem FarApart.disjoint {R : ℕ} {d : ℝ} {U V : Finset Site} (h : FarApart R d (U : Set Site) V) (hd : 0 < d) :
    Disjoint U V :=
  Finset.disjoint_left.2 fun x hU hV => absurd (h x hU x hV) (by rw [siteDist_self]; exact not_le.2 hd)

theorem FarApart.symm {R : ℕ} {d : ℝ} {U V : Set Site} (h : FarApart R d U V) : FarApart R d V U :=
  fun x hx y hy => by rw [siteDist_comm]; exact h y hy x hx

/-- Sites in a square of `R` lattice steps are in a unit square. -/
theorem coveredBy_one {R : ℕ} (hR : 1 ≤ R) {U : Set Site} (lo : Site)
    (h : ∀ x ∈ U, (lo.1 ≤ x.1 ∧ x.1 ≤ lo.1 + R) ∧ lo.2 ≤ x.2 ∧ x.2 ≤ lo.2 + R) : CoveredBy R 1 U := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have key : ∀ l t : ℤ, l ≤ t → t ≤ l + R → |(t : ℝ) / R - ((l : ℝ) / R + 1 / 2)| ≤ 1 / 2 := by
    intro l t h1 h2
    have h1' : (l : ℝ) ≤ t := by exact_mod_cast h1
    have h2' : (t : ℝ) ≤ l + R := by exact_mod_cast h2
    have e1 : (l : ℝ) / R ≤ t / R := div_le_div_of_nonneg_right h1' hR0.le
    have e2 : (t : ℝ) / R ≤ l / R + 1 := by
      rw [div_add_one hR0.ne']; exact div_le_div_of_nonneg_right h2' hR0.le
    rw [abs_le]
    constructor <;> linarith
  refine ⟨fun _ => ((lo.1 : ℝ) / R + 1 / 2, (lo.2 : ℝ) / R + 1 / 2), fun x hx => ⟨0, ?_, ?_⟩⟩
  · exact key _ _ (h x hx).1.1 (h x hx).1.2
  · exact key _ _ (h x hx).2.1 (h x hx).2.2

/-- A finite union of sets in unit squares. -/
theorem CoveredBy.biUnion {R : ℕ} {ι : Type*} (J : Finset ι) (b : ι → Finset Site)
    (h : ∀ j ∈ J, CoveredBy R 1 (b j : Set Site)) : CoveredBy R J.card ((J.biUnion b : Finset Site) : Set Site) := by
  choose! c hc using h
  refine ⟨fun i => c (J.equivFin.symm i) 0, fun x hx => ?_⟩
  obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
  obtain ⟨i, hi⟩ := hc j hj x hxj
  refine ⟨J.equivFin ⟨j, hj⟩, ?_⟩
  rw [Subsingleton.elim i 0] at hi
  simpa using hi

/-- A set covered by `p` unit squares is a union of `p` pieces, and there are at most `p` centres in the set, so that every piece
that is not empty is in the square of radius `1` around a centre. -/
theorem exists_pieces {R p : ℕ} (hR : 1 ≤ R) {U : Finset Site} (hU : CoveredBy R p (U : Set Site)) :
    ∃ (B : Fin p → Finset Site) (A : Finset Site), Finset.univ.biUnion B = U ∧ A ⊆ U ∧ A.card ≤ p ∧
      ∀ i, (B i).Nonempty → ∃ a ∈ A, ∀ y ∈ B i, latDist a y ≤ R := by
  classical
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨c, hc⟩ := hU
  let B : Fin p → Finset Site := fun i =>
    U.filter fun x => |(x.1 : ℝ) / R - (c i).1| ≤ 1 / 2 ∧ |(x.2 : ℝ) / R - (c i).2| ≤ 1 / 2
  have hB : ∀ i, B i ⊆ U := fun i => Finset.filter_subset _ _
  let e : Fin p → Site := fun i => if h : (B i).Nonempty then h.choose else 0
  have he : ∀ i, (B i).Nonempty → e i ∈ B i := by
    intro i hi
    simp only [e, dite_eq_left hi]
    exact hi.choose_spec
  refine ⟨B, (Finset.univ.filter fun i => (B i).Nonempty).image e, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩; exact hB i hi
    · intro hx
      obtain ⟨i, hi⟩ := hc x hx
      exact ⟨i, Finset.mem_filter.2 ⟨hx, hi⟩⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    exact hB i (he i (Finset.mem_filter.1 hi).2)
  · refine Finset.card_image_le.trans ((Finset.card_le_univ _).trans ?_)
    simp
  · intro i hi
    refine ⟨e i, Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩, fun y hy => ?_⟩
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 (he i hi)
    obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 hy
    have key : ∀ (s t : ℤ) (r : ℝ), |(s : ℝ) / R - r| ≤ 1 / 2 → |(t : ℝ) / R - r| ≤ 1 / 2 → |s - t| ≤ (R : ℤ) := by
      intro s t r hs ht
      have h5 : |(s : ℝ) / R - t / R| ≤ 1 := by
        rw [abs_le] at hs ht ⊢
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      rw [← sub_div, abs_div, abs_of_pos hR0, div_le_one hR0] at h5
      exact_mod_cast h5
    exact max_le (key _ _ _ h1 h3) (key _ _ _ h2 h4)

/-- The component of `a` that is normal to one of the four sides of a square. -/
def sideNormal (s : Bool × Bool) (a : ℤ × ℤ) : ℤ :=
  if s.2 then (if s.1 then a.1 else a.2) else -(if s.1 then a.1 else a.2)

/-- The component of `a` along one of the four sides of a square. -/
def sideTangent (s : Bool × Bool) (a : ℤ × ℤ) : ℤ := if s.1 then a.2 else a.1

theorem exists_side {a : ℤ × ℤ} {k : ℤ} (h1 : max |a.1| |a.2| ≤ k) (h2 : k ≤ max |a.1| |a.2|) :
    ∃ s, sideNormal s a = k ∧ -k ≤ sideTangent s a ∧ sideTangent s a ≤ k := by
  obtain ⟨h3, h4⟩ := max_le_iff.1 h1
  have h3' := abs_le.1 h3
  have h4' := abs_le.1 h4
  rcases le_max_iff.1 h2 with h | h
  · rcases le_abs'.1 h with h | h
    · exact ⟨(true, false), by simp only [sideNormal, sideTangent, ite_true, ite_false, Bool.false_eq_true]; omega⟩
    · exact ⟨(true, true), by simp only [sideNormal, sideTangent, ite_true]; omega⟩
  · rcases le_abs'.1 h with h | h
    · exact ⟨(false, false), by simp only [sideNormal, sideTangent, ite_false, Bool.false_eq_true]; omega⟩
    · exact ⟨(false, true), by simp only [sideNormal, sideTangent, ite_true, ite_false, Bool.false_eq_true]; omega⟩

/-- **The outer boundary of a union of squares.** Let `A` be a finite set of centres. The outer vertex boundary of the union of the
squares of radius `k` around `A` is the union of at most `4 |A| (2 (k + 1) / R + 1)` sets in unit squares. Its sites have the distance
at least `k + 1` from all centres, and the distance `k + 1` from one of them. -/
theorem exists_shell_cover {R : ℕ} (hR : 1 ≤ R) (A : Finset Site) (k : ℕ) :
    ∃ (J : Finset (Site × (Bool × Bool) × ℕ)) (b : Site × (Bool × Bool) × ℕ → Finset Site),
      J.card ≤ A.card * (4 * (2 * (k + 1) / R + 1)) ∧
      (∀ j ∈ J, CoveredBy R 1 (b j : Set Site)) ∧
      (∀ j ∈ J, ∀ y ∈ b j, (∀ a ∈ A, (k : ℤ) + 1 ≤ latDist y a) ∧ ∃ a ∈ A, latDist y a ≤ k + 1) ∧
      ∀ x y, Adj x y → (∃ a ∈ A, latDist x a ≤ k) → (¬ ∃ a ∈ A, latDist y a ≤ k) → y ∈ J.biUnion b := by
  classical
  let b : Site × (Bool × Bool) × ℕ → Finset Site := fun j =>
    (Finset.Icc (j.1.1 - (k + 1 : ℤ)) (j.1.1 + (k + 1)) ×ˢ Finset.Icc (j.1.2 - (k + 1 : ℤ)) (j.1.2 + (k + 1))).filter fun y =>
      (∀ a ∈ A, (k : ℤ) + 1 ≤ latDist y a) ∧ sideNormal j.2.1 (y - j.1) = k + 1 ∧
        (j.2.2 * R : ℤ) ≤ sideTangent j.2.1 (y - j.1) + (k + 1) ∧
        sideTangent j.2.1 (y - j.1) + (k + 1) < (j.2.2 * R : ℤ) + R
  have hball : ∀ (a y : Site), y ∈ Finset.Icc (a.1 - (k + 1 : ℤ)) (a.1 + (k + 1)) ×ˢ
      Finset.Icc (a.2 - (k + 1 : ℤ)) (a.2 + (k + 1)) ↔ latDist y a ≤ k + 1 := by
    intro a y
    rw [latDist_le_iff, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    omega
  refine ⟨A ×ˢ Finset.univ ×ˢ Finset.range (2 * (k + 1) / R + 1), b, ?_, ?_, ?_, ?_⟩
  · simp [Finset.card_product]
  · rintro ⟨a, s, m⟩ -
    -- the lower left corner of the unit square
    let t : ℤ := m * R - (k + 1)
    let w : ℤ := if s.2 then (k + 1 : ℤ) else -(k + 1)
    refine coveredBy_one hR (if s.1 then (a.1 + w, a.2 + t) else (a.1 + t, a.2 + w)) fun y hy => ?_
    obtain ⟨-, -, h1, h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
    obtain ⟨s1, s2⟩ := s
    cases s1 <;> cases s2 <;>
      simp only [sideNormal, sideTangent, Prod.fst_sub, Prod.snd_sub, ite_true, ite_false, Bool.false_eq_true, t, w] at h1 h2 h3 ⊢ <;>
      omega
  · rintro ⟨a, s, m⟩ hj y hy
    obtain ⟨h0, h1, -⟩ := Finset.mem_filter.1 hy
    exact ⟨h1, a, (Finset.mem_product.1 hj).1, (hball a y).1 h0⟩
  · rintro x y hxy ⟨a, ha, hxa⟩ hy
    have hfar : ∀ a ∈ A, (k : ℤ) + 1 ≤ latDist y a := by
      intro a' ha'
      by_contra hc
      exact hy ⟨a', ha', by omega⟩
    have hya : latDist y a ≤ k + 1 := by
      have h1 := latDist_triangle y x a
      have h2 := hxy.latDist_le
      rw [latDist_comm] at h2
      omega
    obtain ⟨s, hs1, hs2, hs3⟩ := exists_side (a := y - a) (k := k + 1) hya (hfar a ha)
    have hR0 : (0 : ℤ) < R := by exact_mod_cast hR
    have hT : 0 ≤ sideTangent s (y - a) + (k + 1) := by omega
    set T := sideTangent s (y - a) + ((k : ℤ) + 1) with hTdef
    have hm0 : 0 ≤ T / R := Int.ediv_nonneg hT hR0.le
    have hm : ((T / R).toNat : ℤ) = T / R := Int.toNat_of_nonneg hm0
    have hlt : (T / R).toNat < 2 * (k + 1) / R + 1 := by
      have h1 : T / (R : ℤ) ≤ (2 * (k + 1) : ℤ) / R := Int.ediv_le_ediv hR0 (by omega)
      have h2 : (((2 * (k + 1) / R : ℕ)) : ℤ) = (2 * (k + 1) : ℤ) / R := by push_cast; rfl
      omega
    refine Finset.mem_biUnion.2 ⟨(a, s, (T / R).toNat), ?_, ?_⟩
    · exact Finset.mem_product.2 ⟨ha, Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hlt⟩⟩
    · refine Finset.mem_filter.2 ⟨(hball a y).2 hya, hfar, hs1, ?_, ?_⟩
      · rw [← hTdef, hm]
        exact Int.ediv_mul_le _ hR0.ne'
      · rw [← hTdef, hm]
        have := Int.lt_ediv_add_one_mul_self T hR0
        rw [add_mul, one_mul] at this
        exact this

end IsingParticleCounting
