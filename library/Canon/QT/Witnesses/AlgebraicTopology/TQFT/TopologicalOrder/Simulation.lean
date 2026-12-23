import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Simulation
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Simulation.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace QT.Witnesses.AlgebraicTopology.TQFT.TopologicalOrder.Simulation

/-- The unit `ℂ` of `Vec_ℂ` is simple. -/
instance simple_unit : Simple (𝟙_ (ModuleCat.{0} ℂ)) :=
  (simple_iff_isSimpleModule' _).mpr (inferInstanceAs (IsSimpleModule ℂ ℂ))

/-- The identity of `𝟙 = ℂ` as a ground state of zero anyons of type `𝟙` with total charge
`𝟙`: `Hom(𝟙, 𝟙^{⊗0}) = Hom(𝟙, 𝟙)`. -/
def unitState : anyonSpace (𝟙_ (ModuleCat.{0} ℂ)) (𝟙_ (ModuleCat.{0} ℂ)) 0 :=
  𝟙 (𝟙_ (ModuleCat.{0} ℂ))

/-- The ground state `𝟙` is nonzero (`𝟙` is simple). -/
theorem unitState_ne_zero : unitState ≠ 0 := id_nonzero (𝟙_ (ModuleCat.{0} ℂ))

/-- Degenerate witness (zero qudits, zero anyons): the register `ℂ = (Fin 0 → Fin 2) → ℂ` is
sent to `v ↦ v(∗) • 𝟙 ∈ Hom(𝟙, 𝟙)`, an injective linear map. -/
def zeroQuditDense : DenseEncoding (𝟙_ (ModuleCat.{0} ℂ)) (𝟙_ (ModuleCat.{0} ℂ)) 0 0 2 where
  encode := LinearMap.smulRight (LinearMap.proj (default : Fin 0 → Fin 2)) unitState
  injective := by
    intro v w h
    have h' : v default = w default :=
      smul_left_injective ℂ unitState_ne_zero
        (show v default • unitState = w default • unitState from h)
    funext c
    rwa [Subsingleton.elim c default]

/-- Degenerate witness (zero groups of zero anyons): group charge `𝟙` (simple), the single
fusion tree `𝟙 : 𝟙 → 𝟙^{⊗0}` (`d = 1`), outer fusion `𝟙 : 𝟙 → 𝟙^{⊗0}`. -/
def zeroQuditSparse : SparseEncoding (𝟙_ (ModuleCat.{0} ℂ)) (𝟙_ (ModuleCat.{0} ℂ)) 0 0 1 where
  charge := 𝟙_ (ModuleCat.{0} ℂ)
  simple_charge := simple_unit
  fusionTree := fun _ => unitState
  linearIndependent := linearIndependent_unique_iff.mpr unitState_ne_zero
  outer := unitState
  outer_ne_zero := unitState_ne_zero

/-- The degenerate dense encoding sends the register's unit `1` to the ground state `𝟙`. -/
theorem zeroQuditDense_encode_one : zeroQuditDense.encode 1 = unitState := by
  simp [zeroQuditDense]

open scoped TensorProduct

/-- The character `ψ : ℤ/3 → ℂ`, `ψ j = e^{2πij/3}`. -/
abbrev cubeChar : AddChar (ZMod 3) ℂ := ZMod.stdAddChar

theorem cubeChar_mul_neg (i : ZMod 3) : cubeChar i * cubeChar (-i) = 1 := by
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

/-- The scalar by which `r i` acts on `e_a`: `ψ i` on `e₀`, `ψ(-i)` on `e₁`. -/
def weight (i : ZMod 3) : Fin 2 → ℂ := ![cubeChar i, cubeChar (-i)]

/-- The matrices of the doublet of `D₃ ≅ S₃` on `ℂ²`. -/
def doubletMap : DihedralGroup 3 → Module.End ℂ (Fin 2 → ℂ)
  | .r i => LinearMap.pi ![cubeChar i • LinearMap.proj 0, cubeChar (-i) • LinearMap.proj 1]
  | .sr i => LinearMap.pi ![cubeChar (-i) • LinearMap.proj 1, cubeChar i • LinearMap.proj 0]

theorem doubletMap_r_apply (i : ZMod 3) (v : Fin 2 → ℂ) :
    doubletMap (.r i) v = ![cubeChar i * v 0, cubeChar (-i) * v 1] := by
  funext a; fin_cases a <;> simp [doubletMap]

theorem doubletMap_sr_apply (i : ZMod 3) (v : Fin 2 → ℂ) :
    doubletMap (.sr i) v = ![cubeChar (-i) * v 1, cubeChar i * v 0] := by
  funext a; fin_cases a <;> simp [doubletMap]

/-- The two-dimensional irreducible representation of `S₃ = D₃` on `ℂ²`. -/
def doubletRep : Representation ℂ (DihedralGroup 3) (Fin 2 → ℂ) where
  toFun := doubletMap
  map_one' := by
    refine LinearMap.ext fun v => funext fun a => ?_
    rw [DihedralGroup.one_def, doubletMap_r_apply]
    fin_cases a <;> simp
  map_mul' := by
    rintro (i | i) (j | j) <;> refine LinearMap.ext fun v => funext fun a => ?_ <;>
      fin_cases a <;>
      simp [doubletMap_r_apply, doubletMap_sr_apply, AddChar.map_add_eq_mul, sub_eq_add_neg,
        neg_add_rev] <;> ring

/-- The anyon `X`: the doublet of `S₃` as an object of `Rep(S₃)`. -/
abbrev doublet : Rep.{0} ℂ (DihedralGroup 3) := Rep.of doubletRep

/-- The basis vector `e_a` of `ℂ²`. -/
abbrev ev (a : Fin 2) : Fin 2 → ℂ := Pi.single a 1

/-- The reflection of labels `0 ↔ 1`. -/
def swapLabel : Fin 2 → Fin 2 := ![1, 0]

theorem doubletRep_r_ev (i : ZMod 3) (a : Fin 2) :
    doubletRep (.r i) (ev a) = weight i a • ev a := by
  show doubletMap _ _ = _
  rw [doubletMap_r_apply]
  funext b; fin_cases a <;> fin_cases b <;> simp [weight]

theorem doubletRep_sr_ev (i : ZMod 3) (a : Fin 2) :
    doubletRep (.sr i) (ev a) = weight i a • ev (swapLabel a) := by
  show doubletMap _ _ = _
  rw [doubletMap_sr_apply]
  funext b; fin_cases a <;> fin_cases b <;> simp [weight, swapLabel]

/-- The basis tensor `1 ⊗ e_a ⊗ e_b ⊗ e_c ⊗ e_d` of `X^{⊗4}` (left-nested, like `tensorPow`). -/
def e4 (a b c d : Fin 2) : (tensorPow doublet 4).V :=
  ((((1 : ℂ) ⊗ₜ[ℂ] ev a) ⊗ₜ[ℂ] ev b) ⊗ₜ[ℂ] ev c) ⊗ₜ[ℂ] ev d

theorem tensorPow4_ρ_e4 (g : DihedralGroup 3) (a b c d : Fin 2) :
    (tensorPow doublet 4).ρ g (e4 a b c d) =
      ((((1 : ℂ) ⊗ₜ[ℂ] doubletRep g (ev a)) ⊗ₜ[ℂ] doubletRep g (ev b)) ⊗ₜ[ℂ]
        doubletRep g (ev c)) ⊗ₜ[ℂ] doubletRep g (ev d) := by
  rfl

theorem tensorPow4_ρ_r_e4 (i : ZMod 3) (a b c d : Fin 2) :
    (tensorPow doublet 4).ρ (.r i) (e4 a b c d) =
      (weight i a * weight i b * weight i c * weight i d) • e4 a b c d := by
  rw [tensorPow4_ρ_e4]
  simp only [doubletRep_r_ev, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, e4]
  congr 1; ring

theorem tensorPow4_ρ_sr_e4 (i : ZMod 3) (a b c d : Fin 2) :
    (tensorPow doublet 4).ρ (.sr i) (e4 a b c d) =
      (weight i a * weight i b * weight i c * weight i d) •
        e4 (swapLabel a) (swapLabel b) (swapLabel c) (swapLabel d) := by
  rw [tensorPow4_ρ_e4]
  simp only [doubletRep_sr_ev, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, e4]
  congr 1; ring

@[simp] theorem weight_zero (i : ZMod 3) : weight i 0 = cubeChar i := rfl

@[simp] theorem weight_one (i : ZMod 3) : weight i 1 = cubeChar (-i) := rfl

@[simp] theorem flip_zero : swapLabel 0 = 1 := rfl

@[simp] theorem flip_one : swapLabel 1 = 0 := rfl

theorem flip_flip (a : Fin 2) : swapLabel (swapLabel a) = a := by fin_cases a <;> rfl

/-- The pairing tensor `e_{abcd} + e_{āb̄c̄d̄}` (`ā` the swapped label of `a`). -/
def pairTensor (a b c d : Fin 2) : (tensorPow doublet 4).V :=
  e4 a b c d + e4 (swapLabel a) (swapLabel b) (swapLabel c) (swapLabel d)

/-- A pairing tensor on which the rotations act trivially is `S₃`-invariant. -/
theorem pairTensor_invariant (g : DihedralGroup 3) (a b c d : Fin 2)
    (h₁ : ∀ i, weight i a * weight i b * weight i c * weight i d = 1)
    (h₂ : ∀ i, weight i (swapLabel a) * weight i (swapLabel b) * weight i (swapLabel c) *
      weight i (swapLabel d) = 1) :
    (tensorPow doublet 4).ρ g (pairTensor a b c d) = pairTensor a b c d := by
  rcases g with i | i
  · rw [pairTensor, map_add, tensorPow4_ρ_r_e4, tensorPow4_ρ_r_e4, h₁, h₂, one_smul, one_smul]
  · rw [pairTensor, map_add, tensorPow4_ρ_sr_e4, tensorPow4_ρ_sr_e4, h₁, h₂, one_smul, one_smul,
      flip_flip, flip_flip, flip_flip, flip_flip, add_comm]

theorem balanced (i : ZMod 3) :
    cubeChar i * cubeChar i * cubeChar (-i) * cubeChar (-i) = 1 := by
  linear_combination (cubeChar i * cubeChar (-i) + 1) * cubeChar_mul_neg i

/-- The labels of the three pairings `(12)(34)`, `(13)(24)`, `(14)(23)`. -/
def pairLabel : Fin 3 → Fin 2 × Fin 2 × Fin 2 := ![(0, 1, 1), (1, 0, 1), (1, 1, 0)]

/-- The three invariant pairings of `X^{⊗4}`: `e₀₀₁₁ + e₁₁₀₀`, `e₀₁₀₁ + e₁₀₁₀`, `e₀₁₁₀ + e₁₀₀₁`. -/
def pairing (k : Fin 3) : (tensorPow doublet 4).V :=
  pairTensor 0 (pairLabel k).1 (pairLabel k).2.1 (pairLabel k).2.2

theorem pairing_invariant (g : DihedralGroup 3) (k : Fin 3) :
    (tensorPow doublet 4).ρ g (pairing k) = pairing k := by
  fin_cases k <;>
    exact pairTensor_invariant g _ _ _ _
      (fun i => by simp [pairLabel]; linear_combination balanced i)
      (fun i => by simp [pairLabel]; linear_combination balanced i)

/-- The ground state `𝟙 → X^{⊗4}` of four doublets with total charge `𝟙` whose value at `1` is
the `k`-th invariant pairing: a fusion tree of `Hom(𝟙, X^{⊗4})`. -/
def doubletTree (k : Fin 3) : anyonSpace doublet (𝟙_ (Rep.{0} ℂ (DihedralGroup 3))) 4 :=
  ConcreteCategory.ofHom (C := Rep.{0} ℂ (DihedralGroup 3))
    (LinearMap.intertwiningMap_of_isIntertwiningMap (𝟙_ (Rep.{0} ℂ (DihedralGroup 3))).ρ
      (tensorPow doublet 4).ρ (LinearMap.toSpanSingleton ℂ _ (pairing k))
      (fun g c => by simp [pairing_invariant]))

theorem doubletTree_hom_one (k : Fin 3) : (doubletTree k).hom (1 : ℂ) = pairing k := by
  simp [doubletTree]

/-- Evaluation of a ground state `𝟙 → X^{⊗4}` at `1 ∈ ℂ`. -/
def evalOne :
    anyonSpace doublet (𝟙_ (Rep.{0} ℂ (DihedralGroup 3))) 4 →ₗ[ℂ] (tensorPow doublet 4).V where
  toFun f := f.hom (1 : ℂ)
  map_add' f g := by simp [Rep.add_hom]
  map_smul' c f := by simp [Rep.smul_hom]

/-- The coordinate of `e_{abcd}` on `(((ℂ ⊗ ℂ²) ⊗ ℂ²) ⊗ ℂ²) ⊗ ℂ²`. -/
def coordPlain (a b c d : Fin 2) :
    (((ℂ ⊗[ℂ] (Fin 2 → ℂ)) ⊗[ℂ] (Fin 2 → ℂ)) ⊗[ℂ] (Fin 2 → ℂ)) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  (TensorProduct.rid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map
    ((TensorProduct.rid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map
      ((TensorProduct.rid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map
        ((TensorProduct.rid ℂ ℂ).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a))
        (LinearMap.proj b)) (LinearMap.proj c)) (LinearMap.proj d)

/-- The coordinate of the basis tensor `e_{abcd}` on `X^{⊗4}`. -/
def coord (a b c d : Fin 2) : (tensorPow doublet 4).V →ₗ[ℂ] ℂ := coordPlain a b c d

theorem coord_e4 (a b c d a' b' c' d' : Fin 2) :
    coord a b c d (e4 a' b' c' d') = ev d' d • ev c' c • ev b' b • ev a' a • (1 : ℂ) :=
  rfl

/-- The three pairings are linearly independent: the coordinates of `e₀₀₁₁`, `e₀₁₀₁`, `e₀₁₁₀`
separate them. -/
theorem pairing_linearIndependent : LinearIndependent ℂ pairing := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (coord 0 (pairLabel j).1 (pairLabel j).2.1 (pairLabel j).2.2) hg
  fin_cases j <;> simpa [Fin.sum_univ_three, pairing, pairTensor, pairLabel, coord_e4] using h

/-- The three fusion trees are linearly independent: `Hom(𝟙, X^{⊗4})` has dimension `≥ 3`. -/
theorem doubletTree_linearIndependent : LinearIndependent ℂ doubletTree := by
  refine LinearIndependent.of_comp evalOne ?_
  convert pairing_linearIndependent using 1
  funext k
  exact doubletTree_hom_one k

/-- The unit `ℂ` (the trivial representation) of `Rep(S₃)` is simple. -/
instance simple_unit_rep : Simple (𝟙_ (Rep.{0} ℂ (DihedralGroup 3))) where
  mono_isIso_iff_nonzero {Y} f hf := by
    constructor
    · rintro hiso rfl
      have h := congrArg (fun φ => φ.hom (1 : ℂ)) (IsIso.inv_hom_id (0 : Y ⟶ 𝟙_ _))
      simp at h
    · intro hne
      have hinj : Function.Injective f.hom := (Rep.mono_iff_injective f).1 hf
      obtain ⟨y, hy⟩ : ∃ y, f.hom y ≠ 0 := by
        by_contra! h
        exact hne (Rep.hom_ext (DFunLike.ext _ _ fun x => by simpa [Rep.zero_hom] using h x))
      have hsurj : Function.Surjective f.hom := by
        intro (z : ℂ)
        have hy' : (show ℂ from f.hom y) ≠ 0 := hy
        refine ⟨(z / (show ℂ from f.hom y)) • y, ?_⟩
        rw [map_smul]
        exact div_mul_cancel₀ z hy'
      exact (ConcreteCategory.isIso_iff_bijective f).2 ⟨hinj, hsurj⟩

theorem doubletRep_apply (g : DihedralGroup 3) : doubletRep g = doubletMap g := rfl

theorem cubeChar_one_ne : cubeChar 1 ≠ cubeChar (-1) :=
  fun h => absurd (ZMod.injective_stdAddChar h) (by decide)

/-- A subspace of `ℂ²` stable under `r 1` and containing a vector with nonzero `e₀`-coordinate
contains `e₀`. -/
theorem ev_zero_mem (W : Submodule ℂ (Fin 2 → ℂ)) (hW : ∀ x ∈ W, doubletRep (.r 1) x ∈ W)
    (x : Fin 2 → ℂ) (hx : x ∈ W) (h0 : x 0 ≠ 0) : ev 0 ∈ W := by
  have hc : (cubeChar 1 - cubeChar (-1)) * x 0 ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr cubeChar_one_ne) h0
  have hcomp : doubletRep (.r 1) x - cubeChar (-1) • x =
      ((cubeChar 1 - cubeChar (-1)) * x 0) • ev 0 := by
    funext a
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, doubletRep_apply, doubletMap_r_apply]
    fin_cases a <;> (simp; try ring)
  rw [← inv_smul_smul₀ hc (ev 0), ← hcomp]
  exact W.smul_mem _ (W.sub_mem (hW x hx) (W.smul_mem _ hx))

/-- A subspace of `ℂ²` stable under `r 1` and containing a vector with nonzero `e₁`-coordinate
contains `e₁`. -/
theorem ev_one_mem (W : Submodule ℂ (Fin 2 → ℂ)) (hW : ∀ x ∈ W, doubletRep (.r 1) x ∈ W)
    (x : Fin 2 → ℂ) (hx : x ∈ W) (h1 : x 1 ≠ 0) : ev 1 ∈ W := by
  have hc : (cubeChar (-1) - cubeChar 1) * x 1 ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr cubeChar_one_ne.symm) h1
  have hcomp : doubletRep (.r 1) x - cubeChar 1 • x =
      ((cubeChar (-1) - cubeChar 1) * x 1) • ev 1 := by
    funext a
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, doubletRep_apply, doubletMap_r_apply]
    fin_cases a <;> (simp; try ring)
  rw [← inv_smul_smul₀ hc (ev 1), ← hcomp]
  exact W.smul_mem _ (W.sub_mem (hW x hx) (W.smul_mem _ hx))

/-- The only `S₃`-stable subspaces of `ℂ²` are `0` and `ℂ²`: a nonzero stable subspace is `⊤`. -/
theorem doublet_stable_eq_top (W : Submodule ℂ (Fin 2 → ℂ))
    (hW : ∀ g, ∀ x ∈ W, doubletRep g x ∈ W) (x : Fin 2 → ℂ) (hx : x ∈ W) (hne : x ≠ 0) :
    W = ⊤ := by
  have hsr0 : ∀ a, doubletRep (.sr 0) (ev a) = ev (swapLabel a) := fun a => by
    rw [doubletRep_sr_ev]; fin_cases a <;> simp
  have h01 : ev 0 ∈ W ∧ ev 1 ∈ W := by
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun h1 => hne (funext fun a => by fin_cases a <;> simp [h0, h1])
      have e1 := ev_one_mem W (hW _) x hx h1
      exact ⟨by simpa [hsr0] using hW (.sr 0) _ e1, e1⟩
    · have e0 := ev_zero_mem W (hW _) x hx h0
      exact ⟨e0, by simpa [hsr0] using hW (.sr 0) _ e0⟩
  refine eq_top_iff.mpr fun v _ => ?_
  have hv : v = v 0 • ev 0 + v 1 • ev 1 := by
    funext a; fin_cases a <;> simp
  rw [hv]
  exact W.add_mem (W.smul_mem _ h01.1) (W.smul_mem _ h01.2)

/-- The anyon `X` is simple: the doublet is an irreducible representation of `S₃`. -/
instance simple_doublet : Simple doublet where
  mono_isIso_iff_nonzero {Y} f hf := by
    constructor
    · rintro hiso rfl
      have h := congrArg (fun φ => φ.hom (ev 0) 0) (IsIso.inv_hom_id (0 : Y ⟶ doublet))
      simp only [comp_zero, Rep.zero_hom, Rep.hom_id] at h
      change (0 : Fin 2 → ℂ) 0 = ev 0 0 at h
      simp at h
    · intro hne
      have hinj : Function.Injective f.hom := (Rep.mono_iff_injective f).1 hf
      obtain ⟨y, hy⟩ : ∃ y, f.hom y ≠ 0 := by
        by_contra! h
        exact hne (Rep.hom_ext (DFunLike.ext _ _ fun x => by simpa [Rep.zero_hom] using h x))
      let W : Submodule ℂ (Fin 2 → ℂ) := LinearMap.range f.hom.toLinearMap
      have hW : ∀ g, ∀ x ∈ W, doubletRep g x ∈ W := by
        rintro g _ ⟨z, rfl⟩
        exact ⟨Y.ρ g z, Rep.hom_comm_apply f g z⟩
      have htop := doublet_stable_eq_top W hW (f.hom y) ⟨y, rfl⟩ hy
      have hsurj : Function.Surjective f.hom := fun (v : Fin 2 → ℂ) => by
        have hv : v ∈ W := htop ▸ Submodule.mem_top
        obtain ⟨z, hz⟩ := hv
        exact ⟨z, hz⟩
      exact (ConcreteCategory.isIso_iff_bijective f).2 ⟨hinj, hsurj⟩

/-- `𝟙 ≅ (𝟙 ⊗ 𝟙) ⊗ 𝟙 = 𝟙^{⊗2}`: the two group charges `𝟙` fuse to the total charge `𝟙`. -/
def outerIso :
    𝟙_ (Rep.{0} ℂ (DihedralGroup 3)) ≅ tensorPow (𝟙_ (Rep.{0} ℂ (DihedralGroup 3))) 2 :=
  (λ_ _).symm ≪≫ whiskerRightIso (λ_ _).symm _

/-- The outer fusion tree `𝟙 → 𝟙^{⊗2}`, the forward map of `outerIso`. -/
def outerUnit :
    𝟙_ (Rep.{0} ℂ (DihedralGroup 3)) ⟶ tensorPow (𝟙_ (Rep.{0} ℂ (DihedralGroup 3))) 2 :=
  outerIso.hom

theorem outerUnit_ne_zero : outerUnit ≠ 0 := by
  intro h
  have h' := congrArg (· ≫ outerIso.inv) h
  simp only [outerUnit, Iso.hom_inv_id, zero_comp] at h'
  exact id_nonzero _ h'

/-- Dense encoding of one qutrit into the fusion space `Hom(𝟙, X^{⊗4})` of four doublet anyons
of `Rep(S₃)` with total charge `𝟙` (three-dimensional, `(2⁴ + 2)/6 = 3`), basis state `|k⟩` sent
to the `k`-th fusion tree (Rowell–Wang §5.1.1 with `X` the simple doublet of `S₃`). -/
def s3QutritDense : DenseEncoding doublet (𝟙_ (Rep.{0} ℂ (DihedralGroup 3))) 4 1 3 where
  encode := Fintype.linearCombination ℂ fun c => doubletTree (c 0)
  injective := by
    have h : LinearIndependent ℂ fun c : Fin 1 → Fin 3 => doubletTree (c 0) :=
      doubletTree_linearIndependent.comp _ fun c c' h => funext fun x => by
        rwa [Fin.fin_one_eq_zero x]
    exact linearIndependent_iff_injective_fintypeLinearCombination.1 h

/-- Sparse encoding of two qutrits (Rowell–Wang §5.1.1, Figure 7, with `X` the doublet of `S₃`):
two groups of `k = 4` doublets, each of simple total charge `t₀ = 𝟙`, the qutrit basis the three
fusion trees of `Hom(𝟙, X^{⊗4})`, the group charges fusing to `t = 𝟙` through `𝟙 ≅ 𝟙 ⊗ 𝟙`.
Witness: uncited. -/
def s3QutritSparse : SparseEncoding doublet (𝟙_ (Rep.{0} ℂ (DihedralGroup 3))) 2 4 3 where
  charge := 𝟙_ _
  simple_charge := simple_unit_rep
  fusionTree := doubletTree
  linearIndependent := doubletTree_linearIndependent
  outer := outerUnit
  outer_ne_zero := outerUnit_ne_zero

end QT.Witnesses.AlgebraicTopology.TQFT.TopologicalOrder.Simulation
