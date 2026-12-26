-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.InfluenceRing

@[expose] public section

/-!
# The influence inside of a good ring

One of the squares of radius between `3n/4` and `7n/8` has a boundary on which the influence of the boundary of the square of radius `n` is at
most `C / a` in the field `a` (`CellTest.exists_ring`). So in the field `u` the total influence in the square of radius `n / 2` is at most
`C / u²` (`CellTest.inner_influence`).
-/

open LatticeGibbs

namespace IsingParticleCounting

variable {C₀ K₁ H : ℝ} {N R l : ℕ} {A : Site → Finset Site}

/-- **A good ring.** -/
theorem CellTest.exists_ring (hT : CellTest C₀ K₁ H N R l A) {C₁ : ℝ} (hP : PlusMeanBound C₁ R) {n : ℕ} (hn : 16 * (H + 2) * R ≤ n)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ m : ℕ, 3 * n ≤ 4 * m ∧ m + 1 ≤ n ∧ pinInfl (betaR R) (scaledField R fun _ => a) (sqr 0 n) (sphere m) ≤
      96 * (34 * K₁ * (28 * (1 + 2 * |C₁|) + 20 * C₀) + C₀ * (48 * (H + 1)) ^ 2) / a := by
  classical
  have hl := hT.hl
  have hH := hT.hH
  have hC₀ := hT.hC₀
  have hK₁ := hT.hK₁
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlR : (l : ℝ) ≤ R := by exact_mod_cast hT.hlR
  have hR0 : (0 : ℝ) < R := by linarith
  have hn96 : 96 * (R : ℝ) ≤ n := by nlinarith
  have hn0 : (0 : ℝ) < n := by nlinarith
  have hn96' : 96 * R ≤ n := by exact_mod_cast hn96
  have hlRN : l ≤ R := hT.hlR
  have hRn : R ≤ n := by omega
  set U : Site → ℝ := fun w => logInfluence R (fun _ => a) (sqr 0 n) (cell l w) with hU
  set σ₀ := ∑ w ∈ annulus H l n 0, U w with hσ
  have hsum := hT.sum_annulus_le hn ha.le ha1
  rw [← hσ] at hsum
  have htot := total_influence hT.cross hP hC₀ hT.hR hRn ha ha1
  have hmem := fun w => mem_annulus (H := H) (n := n) (j := 0) (w := w) hl (by simp only [Nat.cast_zero, zero_mul]; positivity)
  simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero] at hmem
  have hU0 : ∀ w ∈ annulus H l n 0, 0 ≤ U w := fun w hw => hT.logInfluence_nonneg (by linarith [((hmem w).1 hw).2]) ha.le
  have hσ0 : 0 ≤ σ₀ := Finset.sum_nonneg hU0
  -- the rings
  set p := n / 16 with hp
  have hp1 : 1 ≤ p := by omega
  let M := Finset.Ico (3 * n / 4 + 1 + l) (3 * n / 4 + 1 + l + p)
  have hMcard : M.card = p := by simp [M]
  let A' : ℕ → Finset Site := fun m => (annulus H l n 0).filter fun w => (m : ℤ) ≤ l * latDist 0 w + l ∧ l * latDist 0 w ≤ (m : ℤ) + l
  have hring : ∀ m ∈ M, pinInfl (betaR R) (scaledField R fun _ => a) (sqr 0 n) (sphere m) ≤ ∑ w ∈ A' m, U w := by
    intro m hm
    have hm' := Finset.mem_Ico.1 hm
    refine pinInfl_biUnion_le (betaR_nonneg R) (fun x _ => scaledField_nonneg ha.le R x) (A' m) (fun w => cell l w)
      (fun x hx => mem_sqr_iff.2 (by rw [mem_sphere.1 hx]; omega)) (fun w hw => hT.cell_subset ?_) fun x hx => ?_
    · linarith [((hmem w).1 (Finset.mem_filter.1 hw).1).2]
    · obtain ⟨w, hw⟩ := exists_cell hl x
      have h1 := mem_sphere.1 hx
      have h2 := mem_cell hw
      have h3 := latDist_triangle 0 x (cellPt l w)
      rw [latDist_cellPt, latDist_comm x] at h3
      have h4 := mem_sqr_iff.1 hw
      have h5 : (l : ℤ) * latDist 0 w ≤ m + l := by linarith
      refine ⟨w, Finset.mem_filter.2 ⟨(hmem w).2 ?_, by linarith, h5⟩, hw⟩
      have h6 : 3 * n ≤ 4 * (m - l) := by omega
      have h7 : 8 * (m + l) ≤ 7 * n := by omega
      have h8 : l ≤ m := by omega
      have h6' : 3 * (n : ℝ) ≤ 4 * ((m : ℝ) - l) := by
        have : (3 : ℤ) * n ≤ 4 * ((m : ℤ) - l) := by omega
        exact_mod_cast this
      have h7' : 8 * ((m : ℝ) + l) ≤ 7 * n := by exact_mod_cast h7
      have h9 : (m : ℝ) ≤ l * latDist 0 w + l := by
        have : (m : ℤ) ≤ l * latDist 0 w + l := by linarith
        exact_mod_cast this
      have h10 : (l : ℝ) * latDist 0 w ≤ m + l := by exact_mod_cast h5
      constructor <;> linarith
  have hdouble : ∑ m ∈ M, ∑ w ∈ A' m, U w ≤ (2 * l + 1 : ℕ) * σ₀ := by
    refine sum_sum_le M (annulus H l n 0) A' U hU0 (fun m _ => Finset.filter_subset _ _) fun w _ => ?_
    have h0 := latDist_nonneg 0 w
    have hz : 0 ≤ (l : ℤ) * latDist 0 w := mul_nonneg (Int.natCast_nonneg l) h0
    obtain ⟨z, hzz⟩ := Int.eq_ofNat_of_zero_le hz
    have hsub : (M.filter fun m => w ∈ A' m) ⊆ Finset.Icc (z - l) (z + l) := by
      intro m hm
      have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hm).2).2
      rw [hzz] at h1
      rw [Finset.mem_Icc]
      omega
    have h2 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h2
    exact_mod_cast h2.trans (by omega)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
  obtain ⟨m, hm, hmle⟩ := Finset.exists_le_of_sum_le (s := M) (f := fun m => pinInfl (betaR R) (scaledField R fun _ => a) (sqr 0 n) (sphere m))
    (g := fun _ => ((2 * l + 1 : ℕ) : ℝ) * σ₀ / p) (Finset.card_pos.1 (by omega)) (by
      rw [Finset.sum_const, hMcard, nsmul_eq_mul, mul_div_cancel₀ _ hp0.ne']
      exact (Finset.sum_le_sum hring).trans hdouble)
  have hm' := Finset.mem_Ico.1 hm
  refine ⟨m, by omega, by omega, hmle.trans ?_⟩
  -- the constants
  have hp32 : (n : ℝ) ≤ 32 * p := by
    have : n ≤ 32 * p := by omega
    exact_mod_cast this
  set CT := 28 * (1 + 2 * |C₁|) + 20 * C₀ with hCT
  have hCT0 : 0 ≤ CT := by positivity
  set E := C₀ * (48 * (H + 1)) ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have h1 : σ₀ ≤ 34 * K₁ * (CT * (n / R) / a) + E := by
    have := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 34 * K₁)
    linarith
  rw [div_le_div_iff₀ hp0 ha]
  have h2 : ((2 * l + 1 : ℕ) : ℝ) ≤ 3 * l := by push_cast; linarith
  have h3 : (l : ℝ) * (34 * K₁ * (CT * (n / R) / a) + E) * a ≤ n * (34 * K₁ * CT + E) := by
    have e1 : (l : ℝ) * (34 * K₁ * (CT * (n / R) / a) + E) * a = l / R * (n * (34 * K₁ * CT)) + (l * a) * E := by
      field_simp
    rw [e1]
    have h4 : (l : ℝ) / R ≤ 1 := (div_le_one hR0).2 hlR
    have h5 : (l : ℝ) * a ≤ n := by nlinarith
    have h6 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (n : ℝ) * (34 * K₁ * CT))
    have h7 := mul_le_mul_of_nonneg_right h5 hE0
    linarith
  calc ((2 * l + 1 : ℕ) : ℝ) * σ₀ * a ≤ 3 * l * (34 * K₁ * (CT * (n / R) / a) + E) * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 hσ0 (by positivity)) ha.le
    _ = 3 * ((l : ℝ) * (34 * K₁ * (CT * (n / R) / a) + E) * a) := by ring
    _ ≤ 3 * (n * (34 * K₁ * CT + E)) := by linarith
    _ ≤ 3 * (32 * p * (34 * K₁ * CT + E)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp32 (by positivity)) (by norm_num)
    _ = _ := by ring

/-- **The total influence inside of a good ring is bounded.** -/
theorem CellTest.inner_influence (hT : CellTest C₀ K₁ H N R l A) {C₁ : ℝ} (hP : PlusMeanBound C₁ R) {n : ℕ} (hn : 16 * (H + 2) * R ≤ n)
    {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    influence R (fun _ => u) (sqr 0 n) (sqr 0 (n / 2)) ≤
      384 * (34 * K₁ * (28 * (1 + 2 * |C₁|) + 20 * C₀) + C₀ * (48 * (H + 1)) ^ 2) / u ^ 2 := by
  classical
  obtain ⟨m, hm1, hm2, hm⟩ := hT.exists_ring hP hn (a := u / 2) (by positivity) (by linarith)
  set K := 34 * K₁ * (28 * (1 + 2 * |C₁|) + 20 * C₀) + C₀ * (48 * (H + 1)) ^ 2
  have hβ := betaR_nonneg R
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hT.hR
  have hn96 : 96 * (R : ℝ) ≤ n := by nlinarith [hT.hH]
  have hn96' : 96 * R ≤ n := by exact_mod_cast hn96
  have hR := hT.hR
  set q : ℝ := (R : ℝ) ^ (-(15 / 8 : ℝ)) with hq
  have hq0 : 0 ≤ q := by positivity
  set Λ := sqr 0 n
  set F := sqr 0 (m - 1)
  let h₁ : Site → ℝ := fun x => if x ∈ F then u / 2 * q else u * q
  let d : Site → ℝ := fun x => if x ∈ F then u / 2 * q else 0
  have hh₁ : ∀ x, u / 2 * q ≤ h₁ x := fun x => by simp only [h₁]; split_ifs <;> nlinarith
  have h₁0 : ∀ x, 0 ≤ h₁ x := fun x => (by positivity : 0 ≤ u / 2 * q).trans (hh₁ x)
  have hd0 : ∀ x, 0 ≤ d x := fun x => by simp only [d]; split_ifs <;> positivity
  have hadd : (fun x => h₁ x + d x) = fun _ => u * q := funext fun x => by simp only [h₁, d]; split_ifs <;> ring
  have hTΛ : sphere m ⊆ Λ := fun x hx => mem_sqr_iff.2 (by rw [mem_sphere.1 hx]; omega)
  have hFΛ : F ⊆ Λ := sqr_mono 0 (by omega)
  have hring := boxRatio_sub_le_pinInfl (β := betaR R) (h := h₁) (d := d) (Λ := Λ) (F := F) (T := sphere m) hβ (fun x _ => h₁0 x)
    (fun x _ => hd0 x) hFΛ hTΛ
    (Finset.disjoint_left.2 fun x hx hxT => by
      have h1 := mem_sphere.1 hxT
      have h2 := mem_sqr_iff.1 hx
      omega)
    (fun x hx y hxy hy => by
      have h1 := mem_sqr_iff.1 hx
      have h2 := latDist_triangle 0 x y
      have h3 := hxy.latDist_le
      rw [mem_sqr_iff] at hy
      exact mem_sphere.2 (by omega))
    (fun x hx => by simp only [d, ite_eq_right hx])
  have hanti : pinInfl (betaR R) h₁ Λ (sphere m) ≤ pinInfl (betaR R) (scaledField R fun _ => u / 2) Λ (sphere m) :=
    pinInfl_anti hβ (fun x _ => scaledField_nonneg (by positivity) R x) (fun x _ => hh₁ x) hTΛ
  have hlow := le_boxRatio_sub (β := betaR R) (h := h₁) (d := d) (Λ := Λ) hβ (fun x _ => h₁0 x) fun x _ => hd0 x
  rw [hadd] at hring hlow
  have hsub : sqr 0 (n / 2) ⊆ F := sqr_mono 0 (by omega)
  have hI : u / 2 * influence R (fun _ => u) Λ (sqr 0 (n / 2)) ≤ ∑ x ∈ Λ, d x * siteInfl (betaR R) (fun _ => u * q) Λ x := by
    have h1 : u / 2 * influence R (fun _ => u) Λ (sqr 0 (n / 2)) =
        ∑ x ∈ sqr 0 (n / 2), u / 2 * q * siteInfl (betaR R) (fun _ => u * q) Λ x := by
      rw [influence_eq, ← mul_assoc, Finset.mul_sum]; rfl
    have h2 : ∀ x ∈ sqr 0 (n / 2), u / 2 * q * siteInfl (betaR R) (fun _ => u * q) Λ x =
        d x * siteInfl (betaR R) (fun _ => u * q) Λ x := fun x hx => by simp only [d, ite_eq_left (hsub hx)]
    rw [h1, Finset.sum_congr rfl h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (hsub.trans hFΛ) fun x hx _ => mul_nonneg (hd0 x) (siteInfl_nonneg hβ _ hx)
  have hfin : u / 2 * influence R (fun _ => u) Λ (sqr 0 (n / 2)) ≤ 96 * K / (u / 2) :=
    hI.trans (hlow.trans (hring.trans (hanti.trans hm)))
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hfin
  linarith

end IsingParticleCounting
