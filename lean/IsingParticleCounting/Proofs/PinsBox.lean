-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.PinsSquare
public import IsingParticleCounting.Proofs.PinsDefect

@[expose] public section

/-!
# The influence across one box, with pins on two rows

Let the pins in the square `ball x L` lie on two rows. There is a nonnegative difference `Φ - Ψ` of increasing functions of these pins
with a small size, so that the influence of the spins on the outer boundary `sph x L` on the unit patches around `x` is at most
a multiple of `Φ - Ψ` (`FKGLaw.exists_box_defect`). The influence passes through a square of radius `2`, `5/2` or `3` around `x` whose
horizontal sides are not near the rows. The boundary of this square is covered by small patches that have a distance from the pins
of at least their size, and by four small squares around the points where the vertical sides meet the rows.
-/

open MeasureTheory

namespace IsingParticleCounting

variable {μ : Measure Config}

/-! ### Geometry -/

/-- A set in a square of `R` steps has the diameter at most `R`. -/
theorem CoveredBy.latDist_le {R : ℕ} (hR : 1 ≤ R) {U : Set Site} (hU : CoveredBy R 1 U) {x y : Site} (hx : x ∈ U) (hy : y ∈ U) :
    latDist x y ≤ R := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨c, hc⟩ := hU
  obtain ⟨i, h1, h2⟩ := hc x hx
  obtain ⟨j, h3, h4⟩ := hc y hy
  rw [Subsingleton.elim j i] at h3 h4
  have key : ∀ (s t : ℤ) (r : ℝ), |(s : ℝ) / R - r| ≤ 1 / 2 → |(t : ℝ) / R - r| ≤ 1 / 2 → |s - t| ≤ (R : ℤ) := by
    intro s t r hs ht
    have h5 : |(s : ℝ) / R - t / R| ≤ 1 := by
      rw [abs_le] at hs ht ⊢
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    rw [← sub_div, abs_div, abs_of_pos hR0, div_le_one hR0] at h5
    exact_mod_cast h5
  exact max_le (key _ _ _ h1 h3) (key _ _ _ h2 h4)

/-- Squares of `R'` steps are contained in squares of `R ≥ R'` steps. -/
theorem CoveredBy.mono_scale {R' R p : ℕ} (hR' : 1 ≤ R') (hR : R' ≤ R) {U : Set Site} (hU : CoveredBy R' p U) : CoveredBy R p U := by
  have h0 : (0 : ℝ) < R' := by exact_mod_cast hR'
  have hle : (R' : ℝ) ≤ R := by exact_mod_cast hR
  have h1 : (0 : ℝ) < R := h0.trans_le hle
  obtain ⟨c, hc⟩ := hU
  have key : ∀ (s : ℤ) (r : ℝ), |(s : ℝ) / R' - r| ≤ 1 / 2 → |(s : ℝ) / R - r * R' / R| ≤ 1 / 2 := by
    intro s r hs
    have e : (s : ℝ) / R - r * R' / R = (s / R' - r) * (R' / R) := by field_simp
    have h2 : (R' : ℝ) / R ≤ 1 := (div_le_one h1).2 hle
    rw [e, abs_mul, abs_of_pos (div_pos h0 h1)]
    calc _ ≤ 1 / 2 * (1 : ℝ) := mul_le_mul hs h2 (by positivity) (by norm_num)
      _ = 1 / 2 := mul_one _
  refine ⟨fun i => ((c i).1 * R' / R, (c i).2 * R' / R), fun x hx => ?_⟩
  obtain ⟨i, h2, h3⟩ := hc x hx
  exact ⟨i, key _ _ h2, key _ _ h3⟩

theorem CoveredBy.subset {R p : ℕ} {U U' : Set Site} (hU : CoveredBy R p U) (h : U' ⊆ U) : CoveredBy R p U' := by
  obtain ⟨c, hc⟩ := hU
  exact ⟨c, fun x hx => hc x (h hx)⟩

/-- One of the radii `2`, `5/2`, `3` (up to rounding): the horizontal sides of the square are not near the two rows. -/
theorem exists_radius (x t₁ t₂ : ℤ) {R κ : ℕ} (hκ : 8 * κ ≤ R) (hR : 2 ≤ R) :
    ∃ k : ℕ, 2 * R ≤ k ∧ k ≤ 3 * R + 3 ∧ ∀ t, t = t₁ ∨ t = t₂ → (κ : ℤ) < |x + (k + 1) - t| ∧ (κ : ℤ) < |x - (k + 1) - t| := by
  obtain ⟨g, hg1, hg2⟩ : ∃ g : ℕ, R ≤ 2 * g ∧ 2 * g ≤ R + 1 := ⟨(R + 1) / 2, by omega, by omega⟩
  have hg : 2 * κ < g := by omega
  -- a row is near the horizontal sides of at most one of the squares
  have key : ∀ (t : ℤ) (k k' : ℕ), k + g ≤ k' → (|x + (k + 1) - t| ≤ κ ∨ |x - (k + 1) - t| ≤ κ) →
      ¬ (|x + (k' + 1) - t| ≤ κ ∨ |x - (k' + 1) - t| ≤ κ) := by
    intro t k k' hkk h1 h2
    simp only [abs_le] at h1 h2
    omega
  by_contra hc
  have hc' : ∀ k : ℕ, 2 * R ≤ k → k ≤ 3 * R + 3 →
      ∃ t, (t = t₁ ∨ t = t₂) ∧ (|x + (k + 1) - t| ≤ κ ∨ |x - (k + 1) - t| ≤ κ) := by
    intro k h1 h2
    by_contra h3
    refine hc ⟨k, h1, h2, fun t ht => ?_⟩
    constructor
    · by_contra h4; exact h3 ⟨t, ht, Or.inl (not_lt.1 h4)⟩
    · by_contra h4; exact h3 ⟨t, ht, Or.inr (not_lt.1 h4)⟩
  obtain ⟨a, ha, h4⟩ := hc' (4 * g) (by omega) (by omega)
  obtain ⟨b, hb, h5⟩ := hc' (5 * g) (by omega) (by omega)
  obtain ⟨c, hc, h6⟩ := hc' (6 * g) (by omega) (by omega)
  have hab : a ≠ b := fun h => key a _ _ (by omega) h4 (h ▸ h5)
  have hac : a ≠ c := fun h => key a _ _ (by omega) h4 (h ▸ h6)
  have hbc : b ≠ c := fun h => key b _ _ (by omega) h5 (h ▸ h6)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp_all

/-! ### One patch at a distance from the pins -/

theorem log_sub_log_le_of_lower {u v q e : ℝ} (hq : 0 < q) (he : 0 < e) (hvu : v ≤ u) (hv : e⁻¹ * q ≤ v) :
    Real.log u - Real.log v ≤ e * (q⁻¹ * u - q⁻¹ * v) := by
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hu0 : 0 < u := hv0.trans_le hvu
  rw [← Real.log_div hu0.ne' hv0.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hu0 hv0)).trans ?_
  have h1 : u / v - 1 = (u - v) * v⁻¹ := by field_simp
  have h2 : v⁻¹ ≤ (e⁻¹ * q)⁻¹ := inv_anti₀ (by positivity) hv
  rw [h1]
  refine (mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hvu)).trans (le_of_eq ?_)
  rw [mul_inv, inv_inv]; ring

/-- Let the cross ratio of `β` and `P ∪ V` be at most `C₀`, and let the constant signs on `V` change the probabilities of the constant
signs on `β` by a relative error at most `y`. Then the cross ratio of `β` and `V`, given pins on `P`, is at most a difference of increasing
functions of the pins of the size `4 e^{C₀} y`. -/
theorem FKGLaw.exists_defect_piece (h : FKGLaw μ) {P V β : Finset Site} (hβP : Disjoint β P) (hβV : Disjoint β V)
    {C₀ y : ℝ} (hC : ∀ m, Gam μ ∅ m β (P ∪ V) ≤ C₀)
    (hr : ∀ e c : Bool, |cpr μ V (fun _ => c) β (fun _ => e) - pr μ β fun _ => e| ≤ y * pr μ β fun _ => e) :
    ∃ Φ Ψ : Config → ℝ, IsDefect μ V P (Real.exp C₀ * (4 * y)) Φ Ψ ∧ ∀ n, Gam μ P n β V ≤ Φ n - Ψ n := by
  have := h.prob
  let q : Bool → ℝ := fun e => pr μ β fun _ => e
  have hq : ∀ e, 0 < q e := fun e => h.pos _ _
  let m : Bool → Bool → Config → ℝ := fun c e n => cpr μ (P ∪ V) (P.piecewise n fun _ => c) β fun _ => e
  have hdep : ∀ c e, DependsOn (m c e) (P : Set Site) := fun c e n n' hn =>
    cpr_congr μ (fun x _ => by by_cases hP : x ∈ P <;> simp [hP, hn x]) fun _ _ _ => rfl
  have hle : ∀ (c c' : Bool) (n n' : Config), c ≤ c' → n ≤ n' → ∀ x ∈ P ∪ V,
      P.piecewise n (fun _ => c) x ≤ P.piecewise n' (fun _ => c') x := by
    intro c c' n n' hc hn x _
    by_cases hP : x ∈ P
    · simpa [hP] using hn x
    · simpa [hP] using hc
  have hmt : ∀ c c' n n', c ≤ c' → n ≤ n' → m c true n ≤ m c' true n' := fun c c' n n' hc hn => h.cpr_true_mono (hle c c' n n' hc hn) β
  have hmf : ∀ c c' n n', c ≤ c' → n ≤ n' → m c' false n' ≤ m c false n := fun c c' n n' hc hn => h.cpr_false_anti (hle c c' n n' hc hn) β
  have hft : false ≤ true := Bool.false_le _
  -- lower bound, for all pins
  have hlow : ∀ c e n, (Real.exp C₀)⁻¹ * q e ≤ m c e n := by
    intro c e n
    have h1 := h.le_cpr_of_Gam_le ∅ n (Finset.disjoint_union_right.2 ⟨hβP, hβV⟩) (hC n) (fun _ => e) (P.piecewise n fun _ => c)
    rw [h.cpr_empty, Finset.empty_union, Finset.piecewise_empty, Real.exp_neg] at h1
    exact h1
  -- the pins are averaged out
  have hmean : ∀ c e, cex μ V (fun _ => c) (m c e) = cpr μ V (fun _ => c) β fun _ => e := by
    intro c e
    rw [← h.cex_cpr V (fun _ => c) hβP]
    refine h.cex_congr_fun fun σ hσ => ?_
    change cpr μ (P ∪ V) (P.piecewise σ fun _ => c) β (fun _ => e) = _
    rw [Finset.union_comm P V]
    refine cpr_congr μ (fun x hx => ?_) fun _ _ _ => rfl
    by_cases hP : x ∈ P
    · simp [hP]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hP, hσ x ((Finset.mem_union.1 hx).resolve_right hP)]
  let F : Bool → Config → ℝ := fun c n => (q true)⁻¹ * m c true n - (q false)⁻¹ * m c false n
  have hFmono : ∀ c c' n n', c ≤ c' → n ≤ n' → F c n ≤ F c' n' := fun c c' n n' hc hn =>
    sub_le_sub (mul_le_mul_of_nonneg_left (hmt c c' n n' hc hn) (inv_nonneg.2 (hq _).le))
      (mul_le_mul_of_nonneg_left (hmf c c' n n' hc hn) (inv_nonneg.2 (hq _).le))
  have hFdep : ∀ c, DependsOn (F c) (P : Set Site) := fun c =>
    dependsOn_op₂ (fun s t => (q true)⁻¹ * s - (q false)⁻¹ * t) (hdep c true) (hdep c false)
  have hFmean : ∀ c, cex μ V (fun _ => c) (F c) =
      (q true)⁻¹ * cpr μ V (fun _ => c) β (fun _ => true) - (q false)⁻¹ * cpr μ V (fun _ => c) β fun _ => false := by
    intro c
    rw [← hmean, ← hmean, ← h.cex_const_mul, ← h.cex_const_mul]
    exact h.cex_sub V _ (dependsOn_op ((q true)⁻¹ * ·) (hdep c true)) (dependsOn_op ((q false)⁻¹ * ·) (hdep c false))
  have hnear : ∀ c e, 1 - y ≤ (q e)⁻¹ * cpr μ V (fun _ => c) β (fun _ => e) ∧ (q e)⁻¹ * cpr μ V (fun _ => c) β (fun _ => e) ≤ 1 + y := by
    intro c e
    obtain ⟨h1, h2⟩ := abs_le.1 (hr e c)
    constructor
    · rw [le_inv_mul_iff₀ (hq e)]
      change q e * (1 - y) ≤ _
      change -(y * q e) ≤ _ - q e at h1
      linarith
    · rw [inv_mul_le_iff₀ (hq e)]
      change _ ≤ q e * (1 + y)
      change _ - q e ≤ y * q e at h2
      linarith
  have hd : IsDefect μ V P (4 * y) (F true) (F false) :=
    { mono_hi := fun n n' hn => hFmono _ _ n n' le_rfl hn
      mono_lo := fun n n' hn => hFmono _ _ n n' le_rfl hn
      dep_hi := hFdep _
      dep_lo := hFdep _
      le := fun n => hFmono _ _ n n hft le_rfl
      size := by
        rw [hFmean, hFmean]
        linarith [(hnear true true).2, (hnear true false).1, (hnear false true).1, (hnear false false).2] }
  refine ⟨_, _, hd.const_mul h (Real.exp_pos C₀).le, fun n => ?_⟩
  rw [h.Gam_eq_cond P n hβV]
  have h1 := log_sub_log_le_of_lower (hq true) (Real.exp_pos C₀) (hmt false true n n hft le_rfl) (hlow false true n)
  have h2 := log_sub_log_le_of_lower (hq false) (Real.exp_pos C₀) (hmf false true n n hft le_rfl) (hlow true false n)
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  simp only [F]
  ring

/-! ### The box -/

/-- **One box.** Let the pins `N` in the square `ball x L` lie on two rows, let `Y(L/R - 5) ≤ y`, and let `M` be a number of scales. There
is a difference `Φ - Ψ` of increasing functions of these pins of the size at most `656 e^{C₀} 4^M y + 24 e^{C₀} (1 - e^{-C₀})^M`, so that
`Φ n - Ψ n ≤ ε` implies `Γ_n(B, sph x L) ≤ 6 e^{C₀} ε` for all sets `B` in the unit square around `x`. -/
theorem FKGLaw.exists_box_defect (h : FKGLaw μ) (hM : MarkovLaw μ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {R L M : ℕ} (hL : LocalBound C₀ R μ)
    (hM1 : 1 ≤ M) (hR : 2 ≤ R) (hLR : 8 * R ≤ L) {y : ℝ} (hY : PatchRatio R μ ((L : ℝ) / R - 5) y)
    (hsmall : (1 - Real.exp (-C₀)) ^ M * Real.exp C₀ ≤ 1 / 4) (x : Site) (N : Finset Site) {t₁ t₂ : ℤ}
    (hN : ∀ z ∈ N, z.2 = t₁ ∨ z.2 = t₂) :
    ∃ Φ Ψ : Config → ℝ,
      IsDefect μ (sph x L) (N ∩ ball x L)
        (164 * 4 ^ M * (Real.exp C₀ * (4 * y)) + 4 * (6 * ((1 - Real.exp (-C₀)) ^ M * Real.exp C₀))) Φ Ψ ∧
      ∀ (n : Config) (ε : ℝ), Φ n - Ψ n ≤ ε → Real.exp C₀ * ε ≤ 1 / 4 → ∀ B : Finset Site, (∀ z ∈ B, latDist z x ≤ R) →
        Gam μ (N ∩ ball x L) n B (sph x L) ≤ 6 * (Real.exp C₀ * ε) := by
  classical
  have hR1 : 1 ≤ R := by omega
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR1
  have hy0 : 0 ≤ y := hY.nonneg h
  set η : ℝ := 6 * ((1 - Real.exp (-C₀)) ^ M * Real.exp C₀) with hη
  have hη0 : 0 ≤ η := by
    have h1 : Real.exp (-C₀) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : 0 ≤ 1 - Real.exp (-C₀) := by linarith
    positivity
  set P := N ∩ ball x L with hP
  set V := sph x L with hV
  set κ : ℕ := R / 4 ^ (M + 1) with hκ
  have hw1 : 4 ^ (M + 1) * κ ≤ R := Nat.mul_div_le _ _
  have hw2 : R < 4 ^ (M + 1) * (κ + 1) := Nat.lt_mul_div_succ _ (by positivity)
  have hκR : 8 * κ ≤ R := by
    refine le_trans (Nat.mul_le_mul_right κ ?_) hw1
    calc 8 ≤ 4 ^ (1 + 1) := by norm_num
      _ ≤ 4 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨k, hk1, hk2, hkt⟩ := exists_radius x.2 t₁ t₂ hκR hR
  obtain ⟨J, b, hJ, hb1, hbd, hbs⟩ := exists_shell_cover (R := κ + 1) (by omega) {x} k
  have hbk : ∀ j ∈ J, ∀ z ∈ b j, latDist z x = k + 1 := by
    intro j hj z hz
    obtain ⟨h1, a, ha, h2⟩ := hbd j hj z hz
    rw [Finset.mem_singleton.1 ha] at h2
    have := h1 x (Finset.mem_singleton_self _)
    omega
  have hVk : ∀ v ∈ V, latDist v x = L + 1 := fun v hv => mem_sph.1 hv
  have hPL : ∀ z ∈ P, latDist z x ≤ L := fun z hz => mem_ball.1 (Finset.mem_inter.1 hz).2
  -- the patches at a distance from the pins, and the four squares around the crossings of the vertical sides and the rows
  let far : Site × (Bool × Bool) × ℕ → Finset Site := fun j => (b j).filter fun z => ∀ p ∈ P, (κ : ℤ) + 1 ≤ latDist z p
  let near : Bool × Bool → Finset Site := fun s => (J.biUnion b).filter fun z =>
    z.1 = (if s.1 then x.1 + (k + 1) else x.1 - (k + 1)) ∧ |z.2 - (if s.2 then t₁ else t₂)| ≤ κ ∧ ∃ p ∈ P, latDist z p ≤ κ
  have hfarb : ∀ j, far j ⊆ b j := fun j => Finset.filter_subset _ _
  have hnearT : ∀ s, ∀ z ∈ near s, latDist z x = k + 1 := by
    intro s z hz
    obtain ⟨j, hj, hzj⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hz).1
    exact hbk j hj z hzj
  have hdisV : ∀ X : Finset Site, (∀ z ∈ X, latDist z x = k + 1) → Disjoint X V := fun X hX =>
    Finset.disjoint_left.2 fun z hz hzV => by
      have := hX z hz
      have := hVk z hzV
      omega
  have hdist : ∀ z v : Site, latDist z x = k + 1 → v ∈ V → (L : ℤ) - k ≤ latDist z v := by
    intro z v hz hv
    have h1 := latDist_triangle v z x
    have h2 := hVk v hv
    rw [latDist_comm v z] at h1
    omega
  -- the patches
  have hpiece : ∀ j ∈ J, ∃ Φ Ψ : Config → ℝ, IsDefect μ V P (Real.exp C₀ * (4 * y)) Φ Ψ ∧ ∀ n, Gam μ P n (far j) V ≤ Φ n - Ψ n := by
    intro j hj
    have hfk : ∀ z ∈ far j, latDist z x = k + 1 := fun z hz => hbk j hj z (hfarb j hz)
    have hdV := hdisV _ hfk
    refine h.exists_defect_piece (Finset.disjoint_left.2 fun z hz hzP => ?_) hdV (fun m => ?_) fun e c => ?_
    · have := (Finset.mem_filter.1 hz).2 z hzP
      rw [latDist_self] at this
      omega
    · rcases (far j).eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
      · rw [h0, Gam_empty_left h]; exact hC₀
      · refine hL.gam_le (k := κ + 1) (by omega) (by omega) z₀ ∅ m (fun z hz => ?_) fun z hz v hv => ?_
        · exact (hb1 j hj).latDist_le (by omega) (hfarb j hz) (hfarb j hz₀)
        · rcases Finset.mem_union.1 hv with hv | hv
          · have := (Finset.mem_filter.1 hz).2 v hv
            push_cast
            omega
          · have := hdist z v (hfk z hz) hv
            push_cast
            omega
    · refine (h.ratio_iff hdV e c).1 (hY (far j) V ?_ ?_ e c)
      · exact ((hb1 j hj).mono_scale (by omega) (by omega)).subset (by exact_mod_cast hfarb j)
      · intro z hz v hv
        refine le_siteDist hR1 ?_
        have h1 := hdist z v (hfk z hz) hv
        have h2 : (L : ℤ) - 5 * R ≤ latDist z v := by omega
        have h3 : (L : ℝ) - 5 * R ≤ latDist z v := by exact_mod_cast h2
        rw [sub_mul, div_mul_cancel₀ _ hR0.ne']
        exact h3
  choose! Φ Ψ hdef hGam using hpiece
  -- the four squares
  have hnear : ∀ (s : Bool × Bool) (n : Config), Gam μ P n (near s) V ≤ η := by
    intro s n
    rcases (near s).eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
    · rw [h0, Gam_empty_left h]; exact hη0
    rcases Nat.eq_zero_or_pos κ with hκ0 | hκ0
    · have hsub : near s \ P = ∅ := by
        refine Finset.sdiff_eq_empty_iff_subset.2 fun z hz => ?_
        obtain ⟨p, hp, hzp⟩ := (Finset.mem_filter.1 hz).2.2.2
        have h1 : z = p := by
          rw [hκ0, latDist_le_iff] at hzp
          refine Prod.ext ?_ ?_ <;> push_cast at hzp <;> omega
        exact h1 ▸ hp
      rw [← Gam_sdiff, hsub, Gam_empty_left h]
      exact hη0
    · have hw3 : 4 ^ (M + 1) * κ = 2 * (4 ^ M * (2 * κ)) := by ring
      have hw4 : 4 ^ (M + 1) * (2 * κ) = 2 * (4 ^ (M + 1) * κ) := by ring
      refine h.Gam_small_square_le hM hL z₀ (k₀ := 2 * κ) (by omega) (fun z hz => ?_) P n M (by omega) (fun v hv => ?_) hsmall
      · obtain ⟨-, h1, h2, -⟩ := Finset.mem_filter.1 hz
        obtain ⟨-, h3, h4, -⟩ := Finset.mem_filter.1 hz₀
        rw [abs_le] at h2 h4
        rw [latDist_le_iff]
        push_cast
        omega
      · have h1 := hdist z₀ v (hnearT s z₀ hz₀) hv
        rw [latDist_comm] at h1
        rw [hw4]
        omega
  -- all pieces together
  let J' : Finset ((Site × (Bool × Bool) × ℕ) ⊕ (Bool × Bool)) := J.disjSum Finset.univ
  let b' : (Site × (Bool × Bool) × ℕ) ⊕ (Bool × Bool) → Finset Site := Sum.elim far near
  have hb'k : ∀ j ∈ J', ∀ z ∈ b' j, latDist z x = k + 1 := by
    rintro (j | s) hj z hz
    · exact hbk j (Finset.inl_mem_disjSum.1 hj) z (hfarb j hz)
    · exact hnearT s z hz
  have hsum : ∀ n, ∑ j ∈ J', Gam μ P n (b' j) V ≤ (∑ j ∈ J, Φ j n + 4 * η) - (∑ j ∈ J, Ψ j n + 0) := by
    intro n
    rw [Finset.sum_disjSum]
    have h1 : ∑ j ∈ J, Gam μ P n (b' (Sum.inl j)) V ≤ ∑ j ∈ J, (Φ j n - Ψ j n) := Finset.sum_le_sum fun j hj => hGam j hj n
    have h2 : ∑ s : Bool × Bool, Gam μ P n (b' (Sum.inr s)) V ≤ ∑ _s : Bool × Bool, η := Finset.sum_le_sum fun s _ => hnear s n
    rw [Finset.sum_sub_distrib] at h1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    have h3 : ((Fintype.card (Bool × Bool) : ℕ) : ℝ) = 4 := by simp
    rw [h3] at h2
    linarith
  have hcover : ∀ z ∈ J.biUnion b, z ∈ J'.biUnion b' := by
    intro z hz
    obtain ⟨j, hj, hzj⟩ := Finset.mem_biUnion.1 hz
    by_cases hc : ∀ p ∈ P, (κ : ℤ) + 1 ≤ latDist z p
    · exact Finset.mem_biUnion.2 ⟨Sum.inl j, Finset.inl_mem_disjSum.2 hj, Finset.mem_filter.2 ⟨hzj, hc⟩⟩
    · push Not at hc
      obtain ⟨p, hp, hzp⟩ := hc
      have hzp' : latDist z p ≤ κ := by omega
      obtain ⟨h1, h2⟩ := latDist_le_iff.1 hzp'
      have h3 := hkt p.2 (hN p (Finset.mem_inter.1 hp).1)
      have h4 := hbk j hj z hzj
      have h5 : z.1 = x.1 + (k + 1) ∨ z.1 = x.1 - (k + 1) := by
        have h6 := latDist_le_iff.1 h4.le
        have h7 : ¬ latDist z x ≤ k := by omega
        rw [latDist_le_iff] at h7
        rw [lt_abs, lt_abs] at h3
        omega
      have h8 : |z.2 - p.2| ≤ κ := abs_le.2 ⟨by omega, by omega⟩
      refine Finset.mem_biUnion.2 ?_
      rcases h5 with h5 | h5 <;> rcases hN p (Finset.mem_inter.1 hp).1 with h9 | h9
      · exact ⟨Sum.inr (true, true), Finset.inr_mem_disjSum.2 (Finset.mem_univ _),
          Finset.mem_filter.2 ⟨hz, by simpa using h5, by simpa [← h9] using h8, p, hp, hzp'⟩⟩
      · exact ⟨Sum.inr (true, false), Finset.inr_mem_disjSum.2 (Finset.mem_univ _),
          Finset.mem_filter.2 ⟨hz, by simpa using h5, by simpa [← h9] using h8, p, hp, hzp'⟩⟩
      · exact ⟨Sum.inr (false, true), Finset.inr_mem_disjSum.2 (Finset.mem_univ _),
          Finset.mem_filter.2 ⟨hz, by simpa using h5, by simpa [← h9] using h8, p, hp, hzp'⟩⟩
      · exact ⟨Sum.inr (false, false), Finset.inr_mem_disjSum.2 (Finset.mem_univ _),
          Finset.mem_filter.2 ⟨hz, by simpa using h5, by simpa [← h9] using h8, p, hp, hzp'⟩⟩
  refine ⟨_, _, ((IsDefect.sum h J hdef).add h (IsDefect.const h V P (s := 4 * η) (by positivity))).mono_size ?_, ?_⟩
  · -- the number of patches
    have hcard : J.card ≤ 164 * 4 ^ M := by
      have h1 : 2 * (k + 1) / (κ + 1) ≤ 40 * 4 ^ M := by
        refine Nat.div_le_of_le_mul ?_
        have h2 : (κ + 1) * (40 * 4 ^ M) = 10 * (4 ^ (M + 1) * (κ + 1)) := by ring
        rw [h2]
        omega
      have h3 : 1 ≤ 4 ^ M := Nat.one_le_pow _ _ (by norm_num)
      rw [Finset.card_singleton, one_mul] at hJ
      omega
    have hcard' : (J.card : ℝ) ≤ 164 * 4 ^ M := by exact_mod_cast hcard
    rw [Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcard' (show 0 ≤ Real.exp C₀ * (4 * y) by positivity)
    linarith
  · intro n ε hε hεs B hB
    have hG := (hsum n).trans hε
    have hBV : Disjoint B V := Finset.disjoint_left.2 fun z hz hzV => by
      have := hB z hz
      have := hVk z hzV
      omega
    have hBT : ∀ z ∈ B, ∀ v ∈ J'.biUnion b', (R : ℤ) + 1 ≤ latDist z v := by
      intro z hz v hv
      obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.1 hv
      have h1 := latDist_triangle v z x
      have h2 := hb'k j hj v hvj
      have h3 := hB z hz
      rw [latDist_comm v z] at h1
      omega
    have hBb : Disjoint B (J'.biUnion b') := Finset.disjoint_left.2 fun z hz hzT => by
      have := hBT z hz z hzT
      rw [latDist_self] at this
      omega
    have hsep := hM (ball x k : Set Site) (P ∪ J'.biUnion b') B V (fun z hz => mem_ball.2 (by have := hB z hz; omega))
      (fun v hv hvb => by
        have h1 := hVk v hv
        have h2 := mem_ball.1 (Finset.mem_coe.1 hvb)
        omega)
      fun z z' hzz hz hz' => Or.inr (Finset.mem_union_right _ (hcover z' (hbs z z' hzz
        ⟨x, Finset.mem_singleton_self _, mem_ball.1 (Finset.mem_coe.1 hz)⟩ fun ⟨a, ha, hza⟩ => hz' (Finset.mem_coe.2 (mem_ball.2 (by
          rwa [Finset.mem_singleton.1 ha] at hza))))))
    have hCB : Gam μ P n B (J'.biUnion b') ≤ C₀ := hL.gam_le (k := R) hR1 le_rfl x P n hB fun z hz v hv => by
      have := hBT z hz v hv
      omega
    refine h.Gam_le_of_osc P n hBV hεs fun e ζ ζ' => ?_
    refine (h.abs_cpr_sub_le_of_separator P n J' b' (fun j hj => hdisV _ (hb'k j hj)) hBb hBV hsep hCB (fun _ => e) ζ ζ').trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le) (cpr_nonneg _ _ _ _ _)

end IsingParticleCounting
