-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation

open Matrix
open scoped BigOperators ComplexOrder
open D5.S3.Quantum.FiniteDimensional
open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence
open D5.S3.Quantum.Entanglement.LocalMarginalCorrelationBlindSpot
open D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation
  (onSite sitePauli bellProjector)

private theorem bellDistanceOnSite_eq : bellDistanceOnSite = onSite := rfl

private theorem bellDistanceSitePauli_eq : bellDistanceSitePauli = sitePauli := by
  have h (i : Fin 3) :
      bellDistancePauli i =
        (if i = 0 then pauliMatrix .X else if i = 1 then pauliMatrix .Y else pauliMatrix .Z) := by
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      norm_num [bellDistancePauli, pauliMatrix, qubitX, qubitZ]
    all_goals first | rfl | norm_num [qubitY]
  funext μ i
  simp only [bellDistanceSitePauli, sitePauli, bellDistanceOnSite_eq, h]

private theorem bellDistanceBellProjector_eq : bellDistanceBellProjector = bellProjector := by
  funext α
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases α <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [bellDistanceBellProjector, bellProjector,
      D5.S3.QuantumBounds.CHSHWitness.bellDensity,
      D5.S3.QuantumBounds.CHSHWitness.bellVector,
      D5.S3.Quantum.QubitWitnesses.bellCoefficients, Matrix.vecMulVec,
      D5.S3.QuantumBounds.CHSHWitness.complex_sqrt_two_inv_mul_self] <;> norm_num <;> ring

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [
    wishpool_target_prop,
    D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation.claim,
    bellDistanceED, D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation.ED,
    bellDistanceBellDiagonal,
    D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation.bellDiagonal,
    bellDistanceBellProjector_eq,
    bellDistanceConcurrence,
    D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation.concurrence,
    bellDistanceSiteQCD,
    D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation.siteQCD,
    bellDistanceRotated,
    D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation.rotated,
    bellDistanceSitePauli_eq, bellDistanceOnSite_eq] using
    D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation.result
