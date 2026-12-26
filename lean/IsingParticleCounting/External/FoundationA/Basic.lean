module
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.
public import IsingParticleCounting.Defs.Main
public import Mathlib
@[expose] public section
namespace LatticeGibbs

section Finite

variable {V : Type*} [Fintype V]

variable [DecidableEq V]

omit [DecidableEq V] in
theorem weight_pos (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) : 0 < weight J g σ :=
  Real.exp_pos _

theorem partitionFn_pos (J : V → V → ℝ) (g : V → ℝ) : 0 < partitionFn J g :=
  Finset.sum_pos (fun σ _ => weight_pos J g σ) Finset.univ_nonempty

noncomputable def spinMean (J : V → V → ℝ) (g : V → ℝ) (x : V) : ℝ :=
  gibbsMean J g (fun σ => spin (σ x))

noncomputable def spinCov (J : V → V → ℝ) (g : V → ℝ) (x y : V) : ℝ :=
  gibbsMean J g (fun σ => spin (σ x) * spin (σ y)) - spinMean J g x * spinMean J g y
end Finite
end LatticeGibbs
