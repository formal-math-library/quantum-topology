import Canon.Skein.Teichmuller.FockGoncharov.LocalSystem
import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Quotient


noncomputable section
open MulAction Matrix Filter Topology
open scoped MatrixGroups

def framingClass.monodromy {G : Type*} [Group G] {B : Subgroup G} {π C : Type*} [Group π]
    [MulAction π C] : framingClass G B π C → orbitRel.Quotient (ConjAct G) (π →* G) :=
  Quotient.map' (fun p => p.1.1) fun _ b ⟨g, hg⟩ => ⟨ConjAct.toConjAct g, by
    subst hg; exact MonoidHom.ext fun x => (ConjAct.toConjAct_smul g (b.1.1 x)).trans rfl⟩

namespace Matrix.SpecialLinearGroup
variable (n : ℕ) (C π : Type*) [Group π] [MulAction π C]

def higherTeichmullerSpace [CircularOrder C] :
    Set (configurationSpace SL(n + 1, ℝ) (FlagVariety n ℝ) C) :=
  positiveMapConfigurations n C ∩ fixedConfigurations SL(n + 1, ℝ) (FlagVariety n ℝ) C π

section PGL
variable {n} {K : Type*} [Field K]

def glMulRescale (g : GL (Fin (n + 1)) K) (s : SL(n + 1, K)) : SL(n + 1, K) :=
  ⟨(g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) * (s : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
      diagonal (Function.update 1 0 ((GeneralLinearGroup.det g)⁻¹ : Kˣ).val), by
    rw [det_mul, det_mul, s.2, det_diagonal, Fin.prod_univ_succ, Function.update_self]
    simp only [← GeneralLinearGroup.val_det_apply, mul_one, Units.val_inv_eq_inv_val, ne_eq,
      Fin.succ_ne_zero, not_false_eq_true, Function.update_of_ne, Pi.one_apply,
      Finset.prod_const_one, Units.ne_zero, mul_inv_cancel₀]⟩

instance : MulAction (GL (Fin (n + 1)) K) (FlagVariety n K) where
  smul g := Quotient.map' (glMulRescale g) fun s t h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    set u := GeneralLinearGroup.det g
    have hD : diagonal (Function.update (1 : Fin (n + 1) → K) 0 (u⁻¹ : Kˣ).val) *
        diagonal (Function.update 1 0 u.val) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp only [Units.val_inv_eq_inv_val, Function.update_self, ne_eq, Units.ne_zero,
          not_false_eq_true, inv_mul_cancel₀]
      · simp only [Units.val_inv_eq_inv_val, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
          Function.update_of_ne, Pi.one_apply, mul_one]
    have hDD : ∀ X : Matrix (Fin (n + 1)) (Fin (n + 1)) K,
        diagonal (Function.update 1 0 (u⁻¹ : Kˣ).val) *
          (diagonal (Function.update 1 0 u.val) * X) = X := by
      intro X
      rw [← Matrix.mul_assoc, hD, Matrix.one_mul]
    let c : SL(n + 1, K) := ⟨diagonal (Function.update 1 0 u.val) *
        ((s⁻¹ * t : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
          diagonal (Function.update 1 0 (u⁻¹ : Kˣ).val), by
      rw [det_mul, det_mul, SpecialLinearGroup.det_coe, det_diagonal, det_diagonal,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Function.update_self, Function.update_self]
      simp only [ne_eq, Fin.succ_ne_zero, not_false_eq_true, Function.update_of_ne, Pi.one_apply,
        Finset.prod_const_one, mul_one, Units.val_inv_eq_inv_val, Units.ne_zero, mul_inv_cancel₀]⟩
    have key : glMulRescale g t = glMulRescale g s * c := by
      have hst : (s : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
          ((s⁻¹ * t : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) = t := by
        rw [← coe_mul, mul_inv_cancel_left]
      apply Subtype.ext
      show (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) * (t : Matrix _ _ K) *
          diagonal (Function.update 1 0 (u⁻¹ : Kˣ).val) =
        (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) * (s : Matrix _ _ K) *
          diagonal (Function.update 1 0 (u⁻¹ : Kˣ).val) * (diagonal (Function.update 1 0 u.val) *
            ((s⁻¹ * t : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
              diagonal (Function.update 1 0 (u⁻¹ : Kˣ).val))
      rw [← hst]
      simp only [Matrix.mul_assoc, hDD]
    rw [key, inv_mul_cancel_left]
    show (c : Matrix (Fin (n + 1)) (Fin (n + 1)) K).BlockTriangular id
    exact ((blockTriangular_diagonal _).mul h).mul (blockTriangular_diagonal _)
  one_smul := Quotient.ind fun s => congrArg Quotient.mk'' (Subtype.ext (by
    simp only [glMulRescale, Units.val_one, one_mul, map_one, inv_one, Function.update_one,
      diagonal_one', mul_one]))
  mul_smul g h := Quotient.ind fun s => congrArg Quotient.mk'' (Subtype.ext (by
    simp only [glMulRescale, map_mul, Units.val_mul, Matrix.mul_assoc,
      diagonal_mul_diagonal]
    congr 4
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp only [_root_.mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val,
        GeneralLinearGroup.val_det_apply, Function.update_self]
    · simp only [_root_.mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val,
        GeneralLinearGroup.val_det_apply, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
        Function.update_of_ne, Pi.one_apply, mul_one]))

instance : MulAction (ProjGenLinGroup (Fin (n + 1)) K) (FlagVariety n K) :=
  ProjGenLinGroup.mulActionOfGL fun u => Quotient.ind fun s => by
    refine (Quotient.sound' ?_ :
      (Quotient.mk'' s : FlagVariety n K) = Quotient.mk'' (glMulRescale _ s)).symm
    rw [QuotientGroup.leftRel_apply]
    show ((s⁻¹ * glMulRescale (GeneralLinearGroup.scalar _ u) s : SL(n + 1, K)) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) K).BlockTriangular id
    have e : ((s⁻¹ * glMulRescale (GeneralLinearGroup.scalar _ u) s : SL(n + 1, K)) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) K) = scalar (Fin (n + 1)) (u : K) *
          diagonal (Function.update 1 0
            ((GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin (n + 1)) u))⁻¹ : Kˣ).val) := by
      rw [coe_mul]
      simp only [glMulRescale, GeneralLinearGroup.coe_scalar]
      rw [(scalar_commute (u : K) (fun x => Commute.all _ x)
        (s : Matrix (Fin (n + 1)) (Fin (n + 1)) K)).eq,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← coe_mul, inv_mul_cancel, coe_one,
        Matrix.one_mul]
    rw [e, scalar_apply]
    exact (blockTriangular_diagonal _).mul (blockTriangular_diagonal _)

instance {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [TopologicalSpace R] :
    TopologicalSpace (ProjGenLinGroup ι R) :=
  inferInstanceAs (TopologicalSpace (GL ι R ⧸ Subgroup.center (GL ι R)))

variable (n K) in
def adjointAction :
    ProjGenLinGroup (Fin (n + 1)) K →* Module.End K (Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
  ProjGenLinGroup.lift
    { toFun := fun g => LinearMap.mulLeft K (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) ∘ₗ
        LinearMap.mulRight K ((g⁻¹ : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
      map_one' := LinearMap.ext fun X => by
        simp only [inv_one, Units.val_one, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.mulRight_apply, Matrix.mul_one, LinearMap.mulLeft_apply, Matrix.one_mul,
          Module.End.one_apply]
      map_mul' := fun g h => LinearMap.ext fun X => by
        simp only [_root_.mul_inv_rev, Units.val_mul, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.mulRight_apply, LinearMap.mulLeft_apply, Module.End.mul_apply,
          Matrix.mul_assoc] }
    (MonoidHom.ext fun u => LinearMap.ext fun X => by
      simp only [MonoidHom.coe_comp, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply,
        LinearMap.coe_comp, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
        MonoidHom.one_apply, Module.End.one_apply, ← map_inv, GeneralLinearGroup.coe_scalar]
      rw [← Matrix.mul_assoc, (scalar_commute (u : K) (fun x => Commute.all _ x) X).eq,
        Matrix.mul_assoc, ← map_mul, Units.mul_inv, map_one, Matrix.mul_one])

variable (n K) in
def adjointActionTraceZero :
    ProjGenLinGroup (Fin (n + 1)) K →*
      Module.End K (LinearMap.ker (traceLinearMap (Fin (n + 1)) K K)) where
  toFun g := (adjointAction n K g).restrict fun X hX => by
    rw [LinearMap.mem_ker, traceLinearMap_apply] at hX ⊢
    induction g using ProjGenLinGroup.induction_on with | mk g => ?_
    rw [adjointAction, ProjGenLinGroup.lift_mk]
    change trace ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
      (X * ((g⁻¹ : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K))) = 0
    rw [trace_mul_comm, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, hX]
  map_one' := LinearMap.ext fun X => Subtype.ext (by
    simp only [LinearMap.coe_restrict_apply, map_one, Module.End.one_apply])
  map_mul' g h := LinearMap.ext fun X => Subtype.ext (by
    simp only [LinearMap.coe_restrict_apply, map_mul, Module.End.mul_apply])

end PGL

variable {n C π} in
def IsPositiveRepresentation [CircularOrder C] (ρ : π →* ProjGenLinGroup (Fin (n + 1)) ℝ) :
    Prop :=
  ∃ ψ : C → FlagVariety n ℝ, (∃ h : ProjGenLinGroup (Fin (n + 1)) ℝ,
    IsPositiveMap n fun c => h • ψ c) ∧ ∀ (γ : π) (c : C), ψ (γ • c) = ρ γ • ψ c

def positiveRepresentations [CircularOrder C] :
    Set (orbitRel.Quotient (ConjAct (ProjGenLinGroup (Fin (n + 1)) ℝ))
      (π →* ProjGenLinGroup (Fin (n + 1)) ℝ)) :=
  {x | ∃ ρ, Quotient.mk'' ρ = x ∧ IsPositiveRepresentation (C := C) ρ}

def positiveLocalSystems [CircularOrder C] :
    Set (orbitRel.Quotient (ConjAct (ProjGenLinGroup (Fin (n + 1)) ℝ))
      (π →* ProjGenLinGroup (Fin (n + 1)) ℝ)) :=
  {x | ∃ p : EquivariantPair π (ProjGenLinGroup (Fin (n + 1)) ℝ) C (FlagVariety n ℝ),
    IsPositiveMap n p.1.2 ∧ Quotient.mk'' p.1.1 = x}

variable {n π} in
def IsAdCompletelyReducible (ρ : π →* (ProjGenLinGroup (Fin (n + 1)) ℝ)) : Prop :=
  Representation.IsSemisimpleRepresentation
    ((adjointAction n ℝ).comp ρ : Representation ℝ π (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))

def hitchinComponent (ι : ProjGenLinGroup (Fin 2) ℝ →* (ProjGenLinGroup (Fin (n + 1)) ℝ))
    (_hι : Continuous ι ∧ ∃ g : GL (Fin (n + 1)) ℝ,
      ProjGenLinGroup.mk g = ι (toPGL ⟨!![1, 1; 0, 1], by
        simp only [det_fin_two_of, mul_one, mul_zero, sub_zero]⟩) ∧
      ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) - 1).rank = n)
    (ρ₀ : π →* ProjGenLinGroup (Fin 2) ℝ)
    (_hρ₀ : Function.Injective ρ₀ ∧ DiscreteTopology ρ₀.range) :
    Set (orbitRel.Quotient (ConjAct (ProjGenLinGroup (Fin (n + 1)) ℝ))
      (π →* ProjGenLinGroup (Fin (n + 1)) ℝ)) :=
  letI : TopologicalSpace (π →* ProjGenLinGroup (Fin (n + 1)) ℝ) :=
    .induced DFunLike.coe inferInstance
  connectedComponentIn {x | ∃ ρ, Quotient.mk'' ρ = x ∧ IsAdCompletelyReducible ρ}
    (Quotient.mk'' (ι.comp ρ₀))

def constrainedPositiveRepresentations [CircularOrder C] (γp γm : π) :
    Set (orbitRel.Quotient (ConjAct (ProjGenLinGroup (Fin (n + 1)) ℝ))
      (π →* ProjGenLinGroup (Fin (n + 1)) ℝ)) :=
  {x | ∃ ρ, Quotient.mk'' ρ = x ∧ IsPositiveRepresentation (C := C) ρ ∧
    (∃ s : SL(n + 1, ℝ), toPGL s = ρ γp ∧ IsPositiveHyperbolic s) ∧ IsConj (ρ γm) (ρ γp)⁻¹}

def constrainedPositiveRepresentationPairs (C₁ π₁ C₂ π₂ : Type*) [Group π₁] [MulAction π₁ C₁]
    [CircularOrder C₁] [Group π₂] [MulAction π₂ C₂] [CircularOrder C₂] (γp : π₁) (γm : π₂) :
    Set (orbitRel.Quotient (ConjAct (ProjGenLinGroup (Fin (n + 1)) ℝ))
        (π₁ →* ProjGenLinGroup (Fin (n + 1)) ℝ) ×
      orbitRel.Quotient (ConjAct (ProjGenLinGroup (Fin (n + 1)) ℝ))
        (π₂ →* ProjGenLinGroup (Fin (n + 1)) ℝ)) :=
  {x | ∃ ρ₁ ρ₂, Quotient.mk'' ρ₁ = x.1 ∧ Quotient.mk'' ρ₂ = x.2 ∧
    IsPositiveRepresentation (C := C₁) ρ₁ ∧ IsPositiveRepresentation (C := C₂) ρ₂ ∧
    (∃ s : SL(n + 1, ℝ), toPGL s = ρ₁ γp ∧ IsPositiveHyperbolic s) ∧ IsConj (ρ₂ γm) (ρ₁ γp)⁻¹}

structure ExtendedEquivariantMap (Γ : Subgroup (GL (Fin 2) ℝ))
    (ρ : Γ →* ProjGenLinGroup (Fin (n + 1)) ℝ)
    (ψ : cuspsSubMulAction Γ → FlagVariety n ℝ) where
  toFun : Γ.extendedFareySet → FlagVariety n ℝ
  map_smul : ∀ (γ : Γ) c, toFun (γ • c) = ρ γ • toFun c
  apply_cusp : ∀ c : cuspsSubMulAction Γ, toFun ⟨c, Or.inl c.2⟩ = ψ c
  tendsto_attracting : ∀ g : Γ, 0 < (g : GL (Fin 2) ℝ).det.val → (g : GL (Fin 2) ℝ).IsHyperbolic →
    ∀ (c : Γ.extendedFareySet) (f : cuspsSubMulAction Γ),
      Tendsto (fun k : ℕ => (g ^ k) • (f : OnePoint ℝ)) atTop (𝓝 (c : OnePoint ℝ)) →
        Tendsto (fun k : ℕ => ρ g ^ k • ψ f) atTop (𝓝 (toFun c))

def positivePoints {K : Type*} [Field K] (P : Set K) : Set (ProjGenLinGroup (Fin (n + 1)) K) :=
  {g | ∃ (A : GL (Fin (n + 1)) K) (s t : List K) (d : Fin (n + 1) → K), ProjGenLinGroup.mk A = g ∧
    s.length = (longestWord n).length ∧ t.length = (longestWord n).length ∧
    (∀ c ∈ s ++ t, c ∈ P) ∧ (∀ i, d i ∈ P) ∧ (A : Matrix _ _ K) =
      (List.zipWith (fun i => Matrix.transvection i.succ i.castSucc) (longestWord n) s).prod *
        diagonal d *
          (List.zipWith (fun i => Matrix.transvection i.castSucc i.succ) (longestWord n) t).prod}

variable {n C} {K : Type*} [Field K]

def triangleProjection (t : Fin 3 → C) :
    configurationSpace SL(n + 1, K) (FlagVariety n K) C →
      configurationSpace SL(n + 1, K) (FlagVariety n K) (Fin 3) :=
  configurationSpace.comap t

def adjointTriangleProjection (t : Fin 3 → C) :
    configurationSpace (ProjGenLinGroup (Fin (n + 1)) K) (FlagVariety n K) C →
      configurationSpace (ProjGenLinGroup (Fin (n + 1)) K) (FlagVariety n K) (Fin 3) :=
  configurationSpace.comap t

variable (n) in
abbrev universalHigherTeichmullerSpace :
    Set (configurationSpace SL(n + 1, ℝ) (FlagVariety n ℝ) (OnePoint ℚ)) :=
  positiveMapConfigurations n (OnePoint ℚ)

end Matrix.SpecialLinearGroup

namespace GLocalSystem
variable {G X : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]

def Iso (L L' : GLocalSystem G X) : Prop :=
  ∃ f : L.E ≃ₜ L'.E, (∀ p, L'.proj (f p) = L.proj p) ∧ ∀ (g : Gᵐᵒᵖ) p, f (g • p) = g • f p

variable (G X) in
def moduli : Type _ := Quot (Iso (G := G) (X := X))

def Flagged.moduli.forget {P : Subgroup G} {Y : Set X} :
    Flagged.moduli G P Y → GLocalSystem.moduli G X :=
  Quot.lift (fun F => Quot.mk _ F.toGLocalSystem) fun _ _ ⟨f, hp, hs, _⟩ => Quot.sound ⟨f, hp, hs⟩

end GLocalSystem
