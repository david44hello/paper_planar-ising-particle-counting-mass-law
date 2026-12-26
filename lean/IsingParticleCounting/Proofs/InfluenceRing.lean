-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.InfluenceTotal

@[expose] public section

/-!
# A ring with a small influence

The bound for the total influence of the boundary of a square, and the sum of the influences on the cells in an annulus. The recursion for
the cells is iterated over a distance of the order of the radius.
-/

open LatticeGibbs

namespace IsingParticleCounting

theorem mem_outerBdry_sqr {n : ℕ} {z : Site} (hz : z ∈ outerBdry (sqr 0 n)) : (n : ℤ) + 1 ≤ latDist 0 z := by
  have := (mem_outerBdry.1 hz).1
  rw [mem_sqr_iff] at this
  omega

/-- The influence of the boundary of a square on plus spins in a set of diameter one away from it. -/
theorem pinInfl_sqr_le {C₀ : ℝ} {R : ℕ} (hX : CrossBound C₀ R) (hR : 1 ≤ R) (h : Site → ℝ) {n k : ℕ} {B : Finset Site} (x : Site)
    (hB : ∀ y ∈ B, latDist x y ≤ R) (hk : ∀ y ∈ B, latDist 0 y ≤ k) (hkn : k + R ≤ n + 1) :
    pinInfl (betaR R) h (sqr 0 n) B ≤ C₀ := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  refine pinInfl_le_of_cross hX (r := 1) (inv_le_one_of_one_le₀ hR1) le_rfl x h (fun y hy => mem_sqr_iff.2 ?_) (fun y hy => ?_)
    fun y hy z hz => ?_
  · have := hk y hy; omega
  · rw [mem_Qr hR zero_le_one, siteDist_eq, div_le_one hR0]
    exact_mod_cast hB y hy
  · have h1 := mem_outerBdry_sqr hz
    have h2 := latDist_triangle 0 y z
    have h3 := hk y hy
    have h4 : (R : ℤ) ≤ latDist y z := by omega
    rw [siteDist_eq, le_div_iff₀ hR0]
    have h5 : (R : ℝ) ≤ latDist y z := by exact_mod_cast h4
    linarith

/-- **The total influence is at most of the order of the length of the boundary.** -/
theorem total_influence {C₀ C₁ : ℝ} {R : ℕ} (hX : CrossBound C₀ R) (hP : PlusMeanBound C₁ R) (hC₀ : 0 ≤ C₀) (hR : 1 ≤ R) {n : ℕ}
    (hn : R ≤ n) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    influence R (fun _ => a) (sqr 0 n) (sqr 0 n) ≤ (28 * (1 + 2 * |C₁|) + 20 * C₀) * (n / R) / a := by
  classical
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hnR : 1 ≤ (n : ℝ) / R := (one_le_div hR0).2 (by exact_mod_cast hn)
  have hβ := betaR_nonneg R
  set q : ℝ := (R : ℝ) ^ (-(15 / 8 : ℝ)) with hq
  have hq0 : 0 ≤ q := by positivity
  have haq : 0 ≤ a * q := by positivity
  set Λ := sqr 0 n
  set F := sqr 0 (n - R)
  let h₁ : Site → ℝ := fun x => if x ∈ F then 0 else a * q
  let d : Site → ℝ := fun x => if x ∈ F then a * q else 0
  have h₁0 : ∀ x, 0 ≤ h₁ x := fun x => by simp only [h₁]; split_ifs <;> [exact le_rfl; exact haq]
  have hd0 : ∀ x, 0 ≤ d x := fun x => by simp only [d]; split_ifs <;> [exact haq; exact le_rfl]
  have hadd : (fun x => h₁ x + d x) = fun _ => a * q := funext fun x => by simp only [h₁, d]; split_ifs <;> ring
  -- the ring at the inner side of the layer
  obtain ⟨J, b, hJ, hb1, hbd, hbs⟩ := exists_shell_cover hR {0} (n - R)
  have hbn : ∀ j ∈ J, ∀ y ∈ b j, latDist 0 y = (n - R : ℕ) + 1 := fun j hj y hy => by
    obtain ⟨h1, a', ha', h2⟩ := hbd j hj y hy
    rw [Finset.mem_singleton.1 ha'] at h2
    have h3 := h1 0 (Finset.mem_singleton_self _)
    rw [latDist_comm]
    omega
  have hbΛ : ∀ j ∈ J, b j ⊆ Λ := fun j hj y hy => mem_sqr_iff.2 (by rw [hbn j hj y hy]; omega)
  have hTΛ : J.biUnion b ⊆ Λ := Finset.biUnion_subset.2 hbΛ
  have hpin : pinInfl (betaR R) h₁ Λ (J.biUnion b) ≤ 20 * C₀ * (n / R) := by
    refine (pinInfl_biUnion_le hβ (fun x _ => h₁0 x) J b hTΛ hbΛ fun x hx => Finset.mem_biUnion.1 hx).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ C₀ fun j hj => ?_).trans ?_
    · obtain ⟨x, hx⟩ := exists_center hR (hb1 j hj)
      refine pinInfl_sqr_le hX hR h₁ (k := n - R + 1) x (fun y hy => ?_) (fun y hy => ?_) (by omega)
      · have := hx y hy
        rw [siteDist_eq, div_le_one hR0] at this
        exact_mod_cast this
      · rw [hbn j hj y hy]; push_cast; exact le_rfl
    · rw [nsmul_eq_mul]
      have h1 : (J.card : ℝ) ≤ 4 * ((2 * ((n - R : ℕ) + 1) / R + 1 : ℕ) : ℝ) := by
        have := hJ
        rw [Finset.card_singleton, one_mul] at this
        exact_mod_cast this
      have h2 := sidePatches_le (R := R) (k := n - R) hR (r := n / R) (by
        rw [div_mul_cancel₀ _ hR0.ne']
        exact_mod_cast Nat.sub_le n R)
      calc (J.card : ℝ) * C₀ ≤ 20 * (n / R) * C₀ := mul_le_mul_of_nonneg_right (by linarith) hC₀
        _ = _ := by ring
  have hring := boxRatio_sub_le_pinInfl (β := betaR R) (h := h₁) (d := d) (Λ := Λ) (F := F) (T := J.biUnion b) hβ (fun x _ => h₁0 x)
    (fun x _ => hd0 x) (sqr_mono 0 (Nat.sub_le n R)) hTΛ
    (Finset.disjoint_left.2 fun x hx hxT => by
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 hxT
      have h1 := hbn j hj x hxj
      have h2 := mem_sqr_iff.1 hx
      omega)
    (fun x hx y hxy hy => hbs x y hxy ⟨0, Finset.mem_singleton_self _, by rw [latDist_comm]; exact mem_sqr_iff.1 hx⟩ (by
      rintro ⟨a', ha', h1⟩
      rw [Finset.mem_singleton.1 ha', latDist_comm] at h1
      exact hy (mem_sqr_iff.2 h1)))
    (fun x hx => by simp only [d, ite_eq_right hx])
  rw [hadd] at hring
  -- the layer
  have hlayer := boxRatio_sub_le (β := betaR R) (h := fun _ => 0) (d := h₁) (Λ := Λ) hβ (fun _ _ => le_rfl) fun x _ => h₁0 x
  have hsum : ∑ x ∈ Λ, h₁ x * siteInfl (betaR R) (fun _ => 0) Λ x =
      a * (q * ∑ x ∈ Λ \ F, siteInfl (betaR R) (fun _ => 0) Λ x) := by
    rw [← mul_assoc, Finset.mul_sum, Finset.sdiff_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ F <;> simp [h₁, hx]
  simp only [zero_add] at hlayer
  rw [hsum] at hlayer
  have hl := sum_layer_le hP hR hn
  have hlow := le_boxRatio_sub (β := betaR R) (h := fun _ => 0) (d := fun _ => a * q) (Λ := Λ) hβ (fun _ _ => le_rfl) fun _ _ => haq
  simp only [zero_add] at hlow
  rw [← Finset.mul_sum] at hlow
  have hI : a * influence R (fun _ => a) Λ Λ = a * q * ∑ x ∈ Λ, siteInfl (betaR R) (fun _ => a * q) Λ x := by
    rw [influence_eq, mul_assoc]; rfl
  rw [le_div_iff₀ ha, mul_comm, hI]
  have hl' : a * (q * ∑ x ∈ Λ \ F, siteInfl (betaR R) (fun _ => 0) Λ x) ≤ 1 * (28 * (1 + 2 * |C₁|) * (n / R)) :=
    mul_le_mul ha1 hl (mul_nonneg hq0 (Finset.sum_nonneg fun x hx => siteInfl_nonneg hβ _ (Finset.mem_sdiff.1 hx).1)) zero_le_one
  linarith

/-- The recursion for the cells in homogeneous fields, and bounded cross ratios, at one scale. -/
structure CellTest (C₀ K₁ H : ℝ) (N R l : ℕ) (A : Site → Finset Site) : Prop where
  hR : 1 ≤ R
  hl : 1 ≤ l
  hlR : l ≤ R
  hH : 4 ≤ H
  hC₀ : 0 ≤ C₀
  hK₁ : 0 ≤ K₁
  cross : CrossBound C₀ R
  near : ∀ w, ∀ w' ∈ A w, (latDist w w' : ℝ) ≤ H + 1
  card : ∀ w, (A w).card ≤ N
  mult : ∀ (w' : Site) (Z : Finset Site), (∀ w ∈ Z, w' ∈ A w) → Z.card ≤ N
  step : ∀ (n : ℕ) (a : ℝ) (w : Site), 0 ≤ a → a ≤ 1 → (l : ℝ) * latDist 0 w + (H + 2) * l ≤ n →
    logInfluence R (fun _ => a) (sqr 0 n) (cell l w) ≤ K₁ * influence R (fun _ => a) (sqr 0 n) (cell l w) +
      1 / (4 * N) * ∑ w' ∈ A w, logInfluence R (fun _ => a) (sqr 0 n) (cell l w')

section Ring

variable {C₀ K₁ H : ℝ} {N R l : ℕ} {A : Site → Finset Site}

theorem mem_cell {w y : Site} (hy : y ∈ cell l w) : latDist 0 y ≤ l * latDist 0 w + l := by
  have h1 := latDist_triangle 0 (cellPt l w) y
  rw [latDist_cellPt] at h1
  have h2 := mem_sqr_iff.1 hy
  linarith

theorem CellTest.cell_subset (_hT : CellTest C₀ K₁ H N R l A) {n : ℕ} {w : Site} (hw : (l : ℝ) * latDist 0 w + l ≤ n) :
    cell l w ⊆ sqr 0 n := fun y hy => by
  have h1 := mem_cell hy
  have h2 : (l : ℤ) * latDist 0 w + l ≤ n := by exact_mod_cast hw
  exact mem_sqr_iff.2 (h1.trans h2)

theorem CellTest.logInfluence_le (hT : CellTest C₀ K₁ H N R l A) {n : ℕ} {w : Site} (hw : (l : ℝ) * latDist 0 w + l + R ≤ n) (a : ℝ) :
    logInfluence R (fun _ => a) (sqr 0 n) (cell l w) ≤ C₀ := by
  have h2 : (l : ℤ) * latDist 0 w + l + R ≤ n := by exact_mod_cast hw
  have h0 : 0 ≤ (l : ℤ) * latDist 0 w := mul_nonneg (Int.natCast_nonneg l) (latDist_nonneg _ _)
  refine pinInfl_sqr_le hT.cross hT.hR _ (k := ((l : ℤ) * latDist 0 w + l).toNat) (cellPt l w) (fun y hy => ?_) (fun y hy => ?_) (by omega)
  · have := mem_sqr_iff.1 hy
    have h3 : (l : ℤ) ≤ R := by exact_mod_cast hT.hlR
    linarith
  · have := mem_cell hy
    omega

theorem scaledField_nonneg {a : ℝ} (ha : 0 ≤ a) (R : ℕ) (x : Site) : 0 ≤ scaledField R (fun _ => a) x :=
  mul_nonneg ha (by positivity)

theorem CellTest.logInfluence_nonneg (hT : CellTest C₀ K₁ H N R l A) {n : ℕ} {w : Site} (hw : (l : ℝ) * latDist 0 w + l ≤ n) {a : ℝ}
    (ha : 0 ≤ a) : 0 ≤ logInfluence R (fun _ => a) (sqr 0 n) (cell l w) :=
  pinInfl_nonneg (betaR_nonneg R) (fun x _ => scaledField_nonneg ha R x) (hT.cell_subset hw)

/-- The cells whose centres have a distance between `3n/4 - j (H+1) λ` and `7n/8 + j (H+1) λ` from the origin. -/
noncomputable def annulus (H : ℝ) (l n j : ℕ) : Finset Site := by
  classical
  exact (sqr 0 (n / l)).filter fun w => 3 / 4 * (n : ℝ) - j * ((H + 1) * l) ≤ l * latDist 0 w ∧
    (l : ℝ) * latDist 0 w ≤ 7 / 8 * n + j * ((H + 1) * l)

theorem mem_annulus (hl : 1 ≤ l) {n j : ℕ} {w : Site} (hj : j * ((H + 1) * l) ≤ n / 16) : w ∈ annulus H l n j ↔
    3 / 4 * (n : ℝ) - j * ((H + 1) * l) ≤ l * latDist 0 w ∧ (l : ℝ) * latDist 0 w ≤ 7 / 8 * n + j * ((H + 1) * l) := by
  classical
  unfold annulus
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h1 : (l : ℝ) * latDist 0 w ≤ n := by linarith [h.2, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h2 : (l : ℤ) * latDist 0 w ≤ n := by exact_mod_cast h1
  have h3 := latDist_nonneg 0 w
  rw [mem_sqr_iff]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h3
  rw [hm] at h2 ⊢
  have h4 : l * m ≤ n := by exact_mod_cast h2
  exact_mod_cast (Nat.le_div_iff_mul_le (by omega)).2 (by rwa [mul_comm])

/-- **The influence on the cells in an annulus.** -/
theorem CellTest.sum_annulus_le (hT : CellTest C₀ K₁ H N R l A) {n : ℕ} (hn : 16 * (H + 2) * R ≤ n) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ∑ w ∈ annulus H l n 0, logInfluence R (fun _ => a) (sqr 0 n) (cell l w) ≤
      34 * K₁ * influence R (fun _ => a) (sqr 0 n) (sqr 0 n) + C₀ * (48 * (H + 1)) ^ 2 := by
  classical
  have hl := hT.hl
  have hH := hT.hH
  have hC₀ := hT.hC₀
  have hK₁ := hT.hK₁
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlR : (l : ℝ) ≤ R := by exact_mod_cast hT.hlR
  have hHl : (H + 2) * l ≤ n / 16 := by nlinarith
  have hn0 : (0 : ℝ) < n := by nlinarith
  have hlRn : (l : ℝ) + R ≤ n / 16 := by nlinarith
  set U : Site → ℝ := fun w => logInfluence R (fun _ => a) (sqr 0 n) (cell l w) with hU
  set I := influence R (fun _ => a) (sqr 0 n) (sqr 0 n) with hI
  have hβ := betaR_nonneg R
  have hi0 : ∀ x ∈ sqr 0 n, 0 ≤ siteInfl (betaR R) (scaledField R fun _ => a) (sqr 0 n) x := fun x hx => siteInfl_nonneg hβ _ hx
  have hI0 : 0 ≤ I := mul_nonneg (by positivity) (Finset.sum_nonneg hi0)
  set D : ℝ := (H + 1) * l with hD
  have hD0 : 0 < D := by positivity
  set J : ℕ := ⌊(n : ℝ) / (16 * D)⌋₊ with hJ
  have hJ1 : (J : ℝ) * D ≤ n / 16 := by
    have := Nat.floor_le (by positivity : 0 ≤ (n : ℝ) / (16 * D))
    rw [← hJ, le_div_iff₀ (by positivity)] at this
    linarith
  have hJ2 : (n : ℝ) / (16 * D) < J + 1 := Nat.lt_floor_add_one _
  have hjD : ∀ j ≤ J, (j : ℝ) * D ≤ n / 16 := fun j hj =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hD0.le).trans hJ1
  -- one step
  have hstep : ∀ j < J, ∑ w ∈ annulus H l n j, U w ≤ 25 * K₁ * I + 1 / 4 * ∑ w ∈ annulus H l n (j + 1), U w := by
    intro j hj
    have hmem := fun w => mem_annulus (w := w) hl (hjD j hj.le)
    have hmem' := fun w => mem_annulus (w := w) hl (hjD (j + 1) hj)
    have hj1 := hjD j hj.le
    have hj2 := hjD (j + 1) hj
    have h1 : ∀ w ∈ annulus H l n j, U w ≤ K₁ * influence R (fun _ => a) (sqr 0 n) (cell l w) + 1 / (4 * N) * ∑ w' ∈ A w, U w' :=
      fun w hw => hT.step n a w ha ha1 (by linarith [((hmem w).1 hw).2])
    have hA : ∀ w ∈ annulus H l n j, A w ⊆ annulus H l n (j + 1) := by
      intro w hw w' hw'
      have h2 := hT.near w w' hw'
      have h3 : (latDist 0 w' : ℝ) ≤ latDist 0 w + latDist w w' := by exact_mod_cast latDist_triangle 0 w w'
      have h4 : (latDist 0 w : ℝ) ≤ latDist 0 w' + latDist w w' := by
        rw [latDist_comm w w']; exact_mod_cast latDist_triangle 0 w' w
      have h5 := (hmem w).1 hw
      have h6 : (l : ℝ) * latDist w w' ≤ D := by rw [hD, mul_comm]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
      have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ l)
      have h8 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ l)
      rw [hmem']
      push_cast
      constructor <;> linarith [h5.1, h5.2]
    have hU0 : ∀ w ∈ annulus H l n (j + 1), 0 ≤ U w := fun w hw => hT.logInfluence_nonneg (by linarith [((hmem' w).1 hw).2]) ha
    have h2 : ∑ w ∈ annulus H l n j, influence R (fun _ => a) (sqr 0 n) (cell l w) ≤ 25 * I := by
      simp only [influence_eq, ← Finset.mul_sum]
      have h3 := sum_sum_le (annulus H l n j) (sqr 0 n) (fun w => cell l w)
        (fun x => siteInfl (betaR R) (scaledField R fun _ => a) (sqr 0 n) x) (N := 25) hi0
        (fun w hw => hT.cell_subset (by linarith [((hmem w).1 hw).2]))
        fun x _ => by exact_mod_cast card_cells_le hl (annulus H l n j) x
      calc _ ≤ (R : ℝ) ^ (-(15 / 8 : ℝ)) * _ := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by rw [hI, influence_eq]; ring
    have h3 : ∑ w ∈ annulus H l n j, ∑ w' ∈ A w, U w' ≤ N * ∑ w' ∈ annulus H l n (j + 1), U w' :=
      sum_sum_le _ _ A U hU0 hA fun w' _ => by
        exact_mod_cast hT.mult w' _ fun w hw => (Finset.mem_filter.1 hw).2
    have h4 : 1 / (4 * (N : ℝ)) * (N * ∑ w' ∈ annulus H l n (j + 1), U w') ≤ 1 / 4 * ∑ w' ∈ annulus H l n (j + 1), U w' := by
      have hs := Finset.sum_nonneg hU0
      rcases Nat.eq_zero_or_pos N with hN | hN
      · rw [hN]; simp only [Nat.cast_zero, zero_mul, mul_zero]; positivity
      · have : (0 : ℝ) < N := by exact_mod_cast hN
        refine le_of_eq ?_
        field_simp
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h5 := mul_le_mul_of_nonneg_left h2 hK₁
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 1 / (4 * N))
    linarith
  have hiter := iterate_quarter (a := fun j => ∑ w ∈ annulus H l n j, U w) (B := 25 * K₁ * I) (by positivity) J hstep
  -- the last term
  have hlast : (1 / 4 : ℝ) ^ J * ∑ w ∈ annulus H l n J, U w ≤ C₀ * (48 * (H + 1)) ^ 2 := by
    have hnl : 1 ≤ (n : ℝ) / l := (one_le_div (by linarith)).2 (by nlinarith)
    have h1 : ∑ w ∈ annulus H l n J, U w ≤ (3 * (n / l)) ^ 2 * C₀ := by
      refine (Finset.sum_le_card_nsmul _ _ C₀ fun w hw => hT.logInfluence_le
        (by linarith [((mem_annulus hl hJ1).1 hw).2]) a).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hC₀
      have h2 : (annulus H l n J).card ≤ (2 * (n / l) + 1) ^ 2 := by
        rw [← card_sqr 0]
        unfold annulus
        exact Finset.card_filter_le _ _
      have h3 : ((annulus H l n J).card : ℝ) ≤ (2 * ((n / l : ℕ) : ℝ) + 1) ^ 2 := by exact_mod_cast h2
      refine h3.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      have h4 : ((n / l : ℕ) : ℝ) ≤ n / l := Nat.cast_div_le
      linarith
    have h2 := quarter_pow_le J
    have h3 : 3 * ((n : ℝ) / l) ≤ 48 * (H + 1) * (J + 1) := by
      have h4 : (n : ℝ) / l = 16 * (H + 1) * (n / (16 * D)) := by rw [hD]; field_simp
      rw [h4]
      nlinarith
    calc (1 / 4 : ℝ) ^ J * ∑ w ∈ annulus H l n J, U w ≤ (1 / 4 : ℝ) ^ J * ((3 * (n / l)) ^ 2 * C₀) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 / ((J : ℝ) + 1) ^ 2 * ((48 * (H + 1) * (J + 1)) ^ 2 * C₀) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 2) hC₀) (by positivity) (by positivity)
      _ = _ := by field_simp
  have : 0 ≤ K₁ * I := by positivity
  linarith

end Ring

end IsingParticleCounting
