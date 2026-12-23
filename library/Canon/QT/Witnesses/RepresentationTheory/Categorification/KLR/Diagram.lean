import Canon.RepresentationTheory.Categorification.KLR.Diagram
import Canon.RepresentationTheory.Categorification.KLR.Diagram.Sanity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases

noncomputable section

open CategoryTheory Module

namespace QT.Witnesses.RepresentationTheory.Categorification.KLR.Diagram

/-- The Cartan matrix of type `A₂`. -/
def cA₂ : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- `A₂` is a generalized Cartan matrix. -/
theorem isGeneralizedCartan_cA₂ : cA₂.IsGeneralizedCartan :=
  ⟨by simp [cA₂, Fin.forall_fin_two], by simp [cA₂, Fin.forall_fin_two],
    by simp [cA₂, Fin.forall_fin_two]⟩

/-- The root datum of `SL₃`: `X = ℤ²` (fundamental weights), `Y = X^*`, `α_j = C_{·j}`,
`α_i^∨ = i`-th coordinate. -/
def sl₃ : cA₂.RootDatum (Fin 2 → ℤ) (Dual ℤ (Fin 2 → ℤ)) where
  isGeneralizedCartan := isGeneralizedCartan_cA₂
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.id
  isPerfPair := inferInstance
  simpleRoot := fun j i => cA₂ i j
  simpleCoroot := fun i => LinearMap.proj i
  injective_simpleRoot := fun a b h => by
    have h0 := congrFun h 0
    fin_cases a <;> fin_cases b <;> simp_all [cA₂]
  injective_simpleCoroot := fun a b h => by
    have h0 := LinearMap.congr_fun h (Pi.single a 1)
    fin_cases a <;> fin_cases b <;> simp at h0 ⊢
  pairing_simpleCoroot_simpleRoot := fun _ _ => rfl

/-- The bilinear form `⟨x, y⟩ = (2 x₁ y₁ + x₁ y₂ + x₂ y₁ + 2 x₂ y₂) / 3 = xᵀ C⁻¹ y` on the weight
lattice of `SL₃`. -/
def sl₃FormFun (x y : Fin 2 → ℤ) : ℚ :=
  ((2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1 : ℤ) : ℚ) / 3

/-- The symmetrized form of `SL₃`: `⟨α_i, α_i⟩ = 2` and `⟨α_i, λ⟩ = α_i^∨(λ)`. -/
def sl₃Form : sl₃.SymmetrizedForm where
  form := LinearMap.mk₂ ℤ sl₃FormFun
    (fun _ _ _ => by simp only [sl₃FormFun, Pi.add_apply]; push_cast; ring)
    (fun _ _ _ => by
      simp only [sl₃FormFun, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]; push_cast; ring)
    (fun _ _ _ => by simp only [sl₃FormFun, Pi.add_apply]; push_cast; ring)
    (fun _ _ _ => by
      simp only [sl₃FormFun, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]; push_cast; ring)
  symm := fun _ _ => by simp only [LinearMap.mk₂_apply, sl₃FormFun]; push_cast; ring
  form_simpleRoot := fun i μ => by
    fin_cases i <;> simp [sl₃, sl₃FormFun, cA₂] <;> ring
  exists_form_simpleRoot_self := fun i =>
    ⟨1, one_pos, by fin_cases i <;> simp [sl₃, sl₃FormFun, cA₂] <;> norm_num⟩

/-- The fundamental weight `ω₁ = (1, 0)` of `SL₃`. -/
def ω₁ : Fin 2 → ℤ := ![1, 0]

/-- A slice of an `SL₃` KL diagram: the crossing `ψ` of the downward strands `1, 2`, with an
upward strand `1` to its left. -/
def crossingSlice : KLR.Slice ([(0, 1), (0, -1), (1, -1)] : KLR.Word (Fin 2))
    [(0, 1), (1, -1), (0, -1)] :=
  ⟨[(0, 1)], .crossing (0, -1) (1, -1), [], by simp [KLR.Generator.bottom], by simp [KLR.Generator.top]⟩

/-- The `SL₃` KL diagram: the crossing of the downward strands `1, 2`, far-left weight `ω₁`. -/
def crossingDiagram : KLR.Diagram (Fin 2) (Fin 2 → ℤ) :=
  ⟨ω₁, [(0, -1), (1, -1)], [(1, -1), (0, -1)], (KLR.Generator.crossing (0, -1) (1, -1)).hom⟩

/-- The `SL₃` KL pair: the word `(1, -2)` (the 1-morphism `F₂ E₁`) at far-left weight `ω₁`. -/
def klPairE₁F₂ : KLR.KLPair (Fin 2) (Fin 2 → ℤ) := ⟨[(0, 1), (1, -1)], ω₁⟩

/-- Khovanov–Lauda's parameters for `SL₃` over `ℚ`: `Q₁₂(u, v) = u + v = Q₂₁(u, v)`,
`Q_ii = 0`. -/
def khovanovLaudaQParameters : KLR.QParameters sl₃Form ℚ :=
  (KLR.Sanity.exists_qParameters_khovanovLaudaQ sl₃ sl₃Form (k := ℚ)).choose

/-- The parameters are Khovanov–Lauda's choice. -/
theorem khovanovLaudaQParameters_Q :
    khovanovLaudaQParameters.Q = KLR.Sanity.khovanovLaudaQ (C := cA₂) ℚ :=
  (KLR.Sanity.exists_qParameters_khovanovLaudaQ sl₃ sl₃Form (k := ℚ)).choose_spec

/-- `Q₁₂(u, v) = u + v`. -/
theorem khovanovLaudaQParameters_Q_zero_one :
    khovanovLaudaQParameters.Q 0 1 = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  rw [khovanovLaudaQParameters_Q]
  simp [KLR.Sanity.khovanovLaudaQ, cA₂]

end QT.Witnesses.RepresentationTheory.Categorification.KLR.Diagram
