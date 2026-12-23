import Canon.Skein.Teichmuller.FockGoncharov.CyclicSet
import Canon.Skein.Teichmuller.FockGoncharov.TotalPositivity
import Canon.Skein.Teichmuller.Higher.Configuration
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Projectivization.Action

noncomputable section
open Matrix Matrix.SpecialLinearGroup
open scoped LinearAlgebra.Projectivization

namespace MulAction
variable {G X : Type*} [Group G] [MulAction G X]

variable (G X) in
abbrev configurationSpace (C : Type*) : Type _ := orbitRel.Quotient G (C → X)

def configurationSpace.mk {C : Type*} (ψ : C → X) : configurationSpace G X C := Quotient.mk _ ψ

def configurationSpace.comap {C C' : Type*} (f : C' → C) :
    configurationSpace G X C → configurationSpace G X C' :=
  Quotient.map (· ∘ f) fun _ _ h => by obtain ⟨g, rfl⟩ := h; exact ⟨g, rfl⟩

variable (G X) in
def cyclicConfigurationSpace (n : ℕ) : Type _ :=
  Quot fun a b : configurationSpace G X (Fin n) => b = configurationSpace.comap (finRotate n) a

variable (G X) in
def fixedConfigurations (C π : Type*) [Group π] [MulAction π C] : Set (configurationSpace G X C) :=
  {x | ∀ γ : π, configurationSpace.comap (fun c => γ⁻¹ • c) x = x}

variable (π G C X : Type*) [Group π] [Group G] [MulAction π C] [MulAction G X]
abbrev EquivariantPair : Type _ :=
  {p : (π →* G) × (C → X) // ∀ (γ : π) (c : C), p.2 (γ • c) = p.1 γ • p.2 c}

instance : MulAction G (EquivariantPair π G C X) where
  smul g p := ⟨((MulAut.conj g).toMonoidHom.comp p.1.1, fun c => g • p.1.2 c), fun γ c => by
    dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [p.2 γ c, mul_smul, inv_smul_smul, mul_smul]⟩
  one_smul p := Subtype.ext (Prod.ext (MonoidHom.ext fun γ => by
      show 1 * p.1.1 γ * 1⁻¹ = p.1.1 γ; rw [one_mul, inv_one, mul_one])
    (funext fun _ => one_smul G _))
  mul_smul g h p := Subtype.ext (Prod.ext (MonoidHom.ext fun γ => by
      show g * h * p.1.1 γ * (g * h)⁻¹ = g * (h * p.1.1 γ * h⁻¹) * g⁻¹
      simp only [_root_.mul_inv_rev, mul_assoc])
    (funext fun c => mul_smul g h _))

end MulAction
open MulAction
namespace Matrix.SpecialLinearGroup
variable (n : ℕ) (K : Type*) [Field K]

abbrev FlagVariety : Type _ :=
  SpecialLinearGroup (Fin (n + 1)) K ⧸ upperBorel (n := Fin (n + 1)) (R := K)

def flagPlus : FlagVariety n K := QuotientGroup.mk 1

def flagMinus : FlagVariety n K := QuotientGroup.mk ((longestWord n).map simpleReflectionLift).prod

def FlagVariety.IsOpposite {n : ℕ} {K : Type*} [Field K] (x y : FlagVariety n K) : Prop :=
  ∃ g : SpecialLinearGroup (Fin (n + 1)) K, g • flagPlus n K = x ∧ g • flagMinus n K = y

def genericConfigurations (C : Type*) :
    Set (configurationSpace (SpecialLinearGroup (Fin (n + 1)) K) (FlagVariety n K) C) :=
  configurationSpace.mk '' {x | Pairwise fun i j => FlagVariety.IsOpposite (x i) (x j)}

def positiveFlagTuple {k : ℕ} (u : ℕ → SpecialLinearGroup (Fin (n + 1)) ℝ) :
    Fin k → FlagVariety n ℝ := fun i =>
  if i.val = 0 then flagPlus n ℝ else ((List.range (i.val - 1)).map u).prod • flagMinus n ℝ

def IsPositiveConfiguration {k : ℕ}
    (c : configurationSpace (SpecialLinearGroup (Fin (n + 1)) ℝ) (FlagVariety n ℝ) (Fin k)) :
    Prop :=
  ∃ u : ℕ → SpecialLinearGroup (Fin (n + 1)) ℝ, (∀ j, u j ∈ positiveUpperUnipotent) ∧
    configurationSpace.mk (positiveFlagTuple n u) = c

def positiveConfigurations (k : ℕ) :
    Set (configurationSpace (SpecialLinearGroup (Fin (n + 1)) ℝ) (FlagVariety n ℝ) (Fin k)) :=
  {c | IsPositiveConfiguration n c}

def IsPositiveMap {C : Type*} [CircularOrder C] (β : C → FlagVariety n ℝ) : Prop :=
  ∀ (k : ℕ) (x : Fin k → C), Function.Injective x →
    (∀ i j l, i < j → j < l → sbtw (x i) (x j) (x l)) →
      IsPositiveConfiguration n (configurationSpace.mk (β ∘ x))

def positiveMapConfigurations (C : Type*) [CircularOrder C] :
    Set (configurationSpace (SpecialLinearGroup (Fin (n + 1)) ℝ) (FlagVariety n ℝ) C) :=
  configurationSpace.mk '' {β | IsPositiveMap n β}

def flagConfigurationLimit (C : Type*) :
    Set ((s : Finset C) →
      configurationSpace (SpecialLinearGroup (Fin (n + 1)) K) (FlagVariety n K) s) :=
  {f | (∀ s : Finset C, f s ∈ genericConfigurations n K s) ∧ ∀ (s t : Finset C) (h : s ⊆ t),
    configurationSpace.comap (fun c : s => (⟨c.1, h c.2⟩ : t)) (f t) = f s}

def flagConfigurationLimit.invariants (C π : Type*) [Group π] [MulAction π C] :
    Set ((s : Finset C) →
      configurationSpace (SpecialLinearGroup (Fin (n + 1)) K) (FlagVariety n K) s) :=
  {f | f ∈ flagConfigurationLimit n K C ∧ ∀ (γ : π) (s : Finset C),
    configurationSpace.comap (fun c : s => (⟨γ • c.1, Finset.mem_map_of_mem _ c.2⟩ :
      s.map (MulAction.toPerm γ).toEmbedding)) (f (s.map (MulAction.toPerm γ).toEmbedding)) = f s}

def flagTwistDiag (t : Kˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  diagonal fun i => if i = 0 then (t : K) else 1

theorem flagTwistDiag_mul (s t : Kˣ) :
    flagTwistDiag n K s * flagTwistDiag n K t = flagTwistDiag n K (s * t) := by
  rw [flagTwistDiag, flagTwistDiag, flagTwistDiag, diagonal_mul_diagonal]
  congr 1; funext i; split_ifs <;> simp

theorem flagTwistDiag_one : flagTwistDiag n K 1 = 1 := by
  rw [flagTwistDiag, ← diagonal_one]; congr 1; funext i; split_ifs <;> rfl

theorem det_flagTwistDiag (t : Kˣ) : (flagTwistDiag n K t).det = t := by
  rw [flagTwistDiag, det_diagonal, Finset.prod_ite_eq' Finset.univ (0 : Fin (n + 1))]
  simp

def glFlagRep (g : GL (Fin (n + 1)) K) (h : SpecialLinearGroup (Fin (n + 1)) K) :
    SpecialLinearGroup (Fin (n + 1)) K :=
  ⟨(g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) * (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
    flagTwistDiag n K (GeneralLinearGroup.det g)⁻¹, by
    rw [det_mul, det_mul, h.2, mul_one, det_flagTwistDiag, ← GeneralLinearGroup.val_det_apply,
      Units.mul_inv]⟩

def flagTwistConj (t : Kˣ) (b : SpecialLinearGroup (Fin (n + 1)) K) :
    SpecialLinearGroup (Fin (n + 1)) K :=
  ⟨flagTwistDiag n K t * b * flagTwistDiag n K t⁻¹, by
    rw [det_mul, det_mul, b.2, mul_one, det_flagTwistDiag, det_flagTwistDiag]; simp⟩

theorem flagTwistConj_mem (t : Kˣ) {b : SpecialLinearGroup (Fin (n + 1)) K}
    (hb : b ∈ upperBorel (n := Fin (n + 1)) (R := K)) :
    flagTwistConj n K t b ∈ upperBorel (n := Fin (n + 1)) (R := K) :=
  ((blockTriangular_diagonal _).mul hb).mul (blockTriangular_diagonal _)

theorem glFlagRep_mul_right (g : GL (Fin (n + 1)) K) (h b : SpecialLinearGroup (Fin (n + 1)) K) :
    glFlagRep n K g (h * b) =
      glFlagRep n K g h * flagTwistConj n K (GeneralLinearGroup.det g) b := by
  apply Subtype.ext
  change _ * ((h * b : SpecialLinearGroup (Fin (n + 1)) K) : Matrix _ _ K) * _ =
    ((_ * _ * _) * (_ * _ * _) : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
  rw [coe_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (flagTwistDiag n K _) (flagTwistDiag n K _), flagTwistDiag_mul,
    inv_mul_cancel, flagTwistDiag_one, Matrix.one_mul]

theorem glFlagRep_one (h : SpecialLinearGroup (Fin (n + 1)) K) : glFlagRep n K 1 h = h := by
  apply Subtype.ext
  change ((1 : GL (Fin (n + 1)) K) : Matrix _ _ K) * _ * flagTwistDiag n K _ = _
  rw [map_one, inv_one, flagTwistDiag_one, Units.val_one, Matrix.mul_one, Matrix.one_mul]

theorem glFlagRep_mul (g g' : GL (Fin (n + 1)) K) (h : SpecialLinearGroup (Fin (n + 1)) K) :
    glFlagRep n K (g * g') h = glFlagRep n K g (glFlagRep n K g' h) := by
  have e : flagTwistDiag n K (GeneralLinearGroup.det (g * g'))⁻¹ =
      flagTwistDiag n K (GeneralLinearGroup.det g')⁻¹ *
        flagTwistDiag n K (GeneralLinearGroup.det g)⁻¹ := by
    rw [flagTwistDiag_mul, map_mul, _root_.mul_inv_rev]
  apply Subtype.ext
  change ((g * g' : GL (Fin (n + 1)) K) : Matrix _ _ K) *
      (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
      flagTwistDiag n K (GeneralLinearGroup.det (g * g'))⁻¹ =
    (g : Matrix _ _ K) * ((g' : Matrix _ _ K) * (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
      flagTwistDiag n K (GeneralLinearGroup.det g')⁻¹) *
      flagTwistDiag n K (GeneralLinearGroup.det g)⁻¹
  rw [e, Units.val_mul]
  simp only [Matrix.mul_assoc]

instance FlagVariety.instMulActionGL : MulAction (GL (Fin (n + 1)) K) (FlagVariety n K) where
  smul g := Quotient.map' (glFlagRep n K g) fun h h' hr => by
    rw [QuotientGroup.leftRel_apply] at hr ⊢
    have e : h' = h * (h⁻¹ * h') := by group
    rw [e, glFlagRep_mul_right, inv_mul_cancel_left]
    exact flagTwistConj_mem n K _ hr
  one_smul := Quotient.ind fun h => congrArg Quotient.mk'' (glFlagRep_one n K h)
  mul_smul g g' := Quotient.ind fun h => congrArg Quotient.mk'' (glFlagRep_mul n K g g' h)

def adjointGenericConfigurations (C : Type*) :
    Set (configurationSpace (GL (Fin (n + 1)) K) (FlagVariety n K) C) :=
  configurationSpace.mk '' {x | Pairwise fun i j => FlagVariety.IsOpposite (x i) (x j)}

def IsAdjointPositiveConfiguration {k : ℕ}
    (c : configurationSpace (GL (Fin (n + 1)) ℝ) (FlagVariety n ℝ) (Fin k)) : Prop :=
  ∃ u : ℕ → SpecialLinearGroup (Fin (n + 1)) ℝ, (∀ j, u j ∈ positiveUpperUnipotent) ∧
    configurationSpace.mk (positiveFlagTuple n u) = c

def adjointPositiveConfigurations (k : ℕ) :
    Set (configurationSpace (GL (Fin (n + 1)) ℝ) (FlagVariety n ℝ) (Fin k)) :=
  {c | IsAdjointPositiveConfiguration n c}

def IsAdjointPositiveMap {C : Type*} [CircularOrder C] (β : C → FlagVariety n ℝ) : Prop :=
  ∀ (k : ℕ) (x : Fin k → C), Function.Injective x →
    (∀ i j l, i < j → j < l → sbtw (x i) (x j) (x l)) →
      IsAdjointPositiveConfiguration n (configurationSpace.mk (β ∘ x))

def adjointPositiveMapConfigurations (C : Type*) [CircularOrder C] :
    Set (configurationSpace (GL (Fin (n + 1)) ℝ) (FlagVariety n ℝ) C) :=
  configurationSpace.mk '' {β | IsAdjointPositiveMap n β}

def adjointFlagConfigurationLimit (C : Type*) :
    Set ((s : Finset C) → configurationSpace (GL (Fin (n + 1)) K) (FlagVariety n K) s) :=
  {f | (∀ s : Finset C, f s ∈ adjointGenericConfigurations n K s) ∧ ∀ (s t : Finset C)
    (h : s ⊆ t), configurationSpace.comap (fun c : s => (⟨c.1, h c.2⟩ : t)) (f t) = f s}

def adjointFlagConfigurationInvariants (C π : Type*) [Group π] [MulAction π C] :
    Set ((s : Finset C) → configurationSpace (GL (Fin (n + 1)) K) (FlagVariety n K) s) :=
  {f | f ∈ adjointFlagConfigurationLimit n K C ∧ ∀ (γ : π) (s : Finset C),
    configurationSpace.comap (fun c : s => (⟨γ • c.1, Finset.mem_map_of_mem _ c.2⟩ :
      s.map (MulAction.toPerm γ).toEmbedding)) (f (s.map (MulAction.toPerm γ).toEmbedding)) = f s}

end Matrix.SpecialLinearGroup
namespace Projectivization
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def edgeCrossRatio (ω : VolumeForm K V 2) :
    configurationSpace (LinearMap.GeneralLinearGroup K V) (ℙ K V) (Fin 4) → K :=
  Quotient.lift (fun x => crossRatio ω (x 0) (x 1) (x 2) (x 3)) fun x y h => by
    have inv (g : LinearMap.GeneralLinearGroup K V) (p₀ p₁ p₂ p₃ : ℙ K V) :
        crossRatio ω (g • p₀) (g • p₁) (g • p₂) (g • p₃) = crossRatio ω p₀ p₁ p₂ p₃ := by
      choose a ha using fun p : ℙ K V =>
        exists_smul_eq_mk_rep K (g • p.rep) ((smul_ne_zero_iff_ne g).2 p.rep_nonzero)
      have hrep (p : ℙ K V) : (g • p).rep = a p • g • p.rep :=
        (congrArg Projectivization.rep (congrArg (g • ·) (mk_rep p))).symm.trans (ha p).symm
      have key (p q : ℙ K V) : ω.form ![(g • p).rep, (g • q).rep] =
          a p * a q * (LinearMap.det (g : V →ₗ[K] V) * ω.form ![p.rep, q.rep]) := by
        have e : ![(g • p).rep, (g • q).rep] =
            fun i => ![(a p : K), a q] i • ((g : V →ₗ[K] V) ∘ ![p.rep, q.rep]) i := by
          funext i; fin_cases i
          exacts [(hrep p).trans (Units.smul_def _ _), (hrep q).trans (Units.smul_def _ _)]
        rw [e, AlternatingMap.map_smul_univ, Fin.prod_univ_two,
          ω.form.eq_smul_basis_det (Module.finBasisOfFinrankEq K V ω.finrank_eq)]
        simp only [AlternatingMap.smul_apply, smul_eq_mul, Module.Basis.det_comp]
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, cons_val_zero, cons_val_one,
          cons_val_fin_one, mul_left_comm, mul_assoc]
      have hc : (a p₀ : K) * a p₁ * a p₂ * a p₃ *
          (LinearMap.det (g : V →ₗ[K] V) * LinearMap.det (g : V →ₗ[K] V)) ≠ 0 := by
        simp only [ne_eq, mul_eq_zero, Units.ne_zero, or_self,
          (LinearMap.isUnit_det _ g.isUnit).ne_zero, not_false_eq_true]
      simp only [crossRatio, VolumeForm.det, key]
      refine Eq.trans ?_ (mul_div_mul_left _ _ hc)
      congr 1 <;> ring
    obtain ⟨g, rfl⟩ := h
    exact inv g _ _ _ _
end Projectivization
