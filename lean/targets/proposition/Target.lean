import Mathlib

open Matrix
open scoped BigOperators ComplexOrder

abbrev BellDistanceMatrix := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

def bellDistanceOnSite (μ : Fin 2) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    BellDistanceMatrix :=
  if μ = 0 then Matrix.of (fun i j => if i.2 = j.2 then U i.1 j.1 else 0)
  else Matrix.of (fun i j => if i.1 = j.1 then U i.2 j.2 else 0)

noncomputable def bellDistancePauli (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  if i = 0 then !![0, 1; 1, 0]
  else if i = 1 then !![0, -Complex.I; Complex.I, 0]
  else !![1, 0; 0, -1]

noncomputable def bellDistanceSitePauli (μ : Fin 2) (i : Fin 3) :
    BellDistanceMatrix :=
  bellDistanceOnSite μ (bellDistancePauli i)

noncomputable def bellDistanceSiteQCD (μ : Fin 2) (σ : BellDistanceMatrix) : ℝ :=
  Complex.re (Matrix.trace (σ * σ)) -
    sSup {x : ℝ | ∃ n : Fin 3 → ℝ,
      (∑ i, n i ^ 2 = 1) ∧
        x = Complex.re (Matrix.trace
          (σ * (∑ i, (n i : ℂ) • bellDistanceSitePauli μ i) * σ *
            (∑ i, (n i : ℂ) • bellDistanceSitePauli μ i)))}

noncomputable def bellDistanceRotated {k : ℕ} (μ : Fin 2) (p : Fin k → ℝ)
    (ρs : Fin k → BellDistanceMatrix) (U : Fin k → Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    BellDistanceMatrix :=
  ∑ j, (p j : ℂ) •
    (bellDistanceOnSite μ (U j) * ρs j * Matrix.conjTranspose (bellDistanceOnSite μ (U j)))

noncomputable def bellDistanceED (ρ : BellDistanceMatrix) : ℝ :=
  sInf {x : ℝ | ∃ (k : ℕ) (p : Fin k → ℝ) (ρs : Fin k → BellDistanceMatrix)
      (_hp : ∀ j, 0 ≤ p j) (_hsum : ∑ j, p j = 1)
      (_hstate : ∀ j, (ρs j).PosSemidef ∧ Matrix.trace (ρs j) = 1)
      (_hmix : ∑ j, (p j : ℂ) • ρs j = ρ),
    x = ∑ μ : Fin 2, sInf {y : ℝ | ∃ U, y = bellDistanceSiteQCD μ (bellDistanceRotated μ p ρs U)}}

noncomputable def bellDistanceBellProjector (α : Fin 4) : BellDistanceMatrix :=
  Matrix.of fun i j =>
    if α = 0 then
      if i = (0, 0) ∧ j = (0, 0) then (1 / 2 : ℂ) else
      if i = (1, 1) ∧ j = (1, 1) then (1 / 2 : ℂ) else
      if i = (0, 0) ∧ j = (1, 1) then (1 / 2 : ℂ) else
      if i = (1, 1) ∧ j = (0, 0) then (1 / 2 : ℂ) else 0
    else if α = 1 then
      if i = (0, 0) ∧ j = (0, 0) then (1 / 2 : ℂ) else
      if i = (1, 1) ∧ j = (1, 1) then (1 / 2 : ℂ) else
      if i = (0, 0) ∧ j = (1, 1) then (-1 / 2 : ℂ) else
      if i = (1, 1) ∧ j = (0, 0) then (-1 / 2 : ℂ) else 0
    else if α = 2 then
      if i = (0, 1) ∧ j = (0, 1) then (1 / 2 : ℂ) else
      if i = (1, 0) ∧ j = (1, 0) then (1 / 2 : ℂ) else
      if i = (0, 1) ∧ j = (1, 0) then (1 / 2 : ℂ) else
      if i = (1, 0) ∧ j = (0, 1) then (1 / 2 : ℂ) else 0
    else
      if i = (0, 1) ∧ j = (0, 1) then (1 / 2 : ℂ) else
      if i = (1, 0) ∧ j = (1, 0) then (1 / 2 : ℂ) else
      if i = (0, 1) ∧ j = (1, 0) then (-1 / 2 : ℂ) else
      if i = (1, 0) ∧ j = (0, 1) then (-1 / 2 : ℂ) else 0

noncomputable def bellDistanceBellDiagonal (p : Fin 4 → ℝ) : BellDistanceMatrix :=
  ∑ α, (p α : ℂ) • bellDistanceBellProjector α

def bellDistanceConcurrence (p : Fin 4 → ℝ) : ℝ :=
  max 0 (2 * Finset.univ.sup' Finset.univ_nonempty p - 1)

def wishpool_target_prop : Prop :=
  ¬ (∀ p : Fin 4 → ℝ, (∀ α, 0 ≤ p α) → ∑ α, p α = 1 →
    bellDistanceED (bellDistanceBellDiagonal p) = 2 * (bellDistanceConcurrence p) ^ 2)
