import Canon.RepresentationTheory.GeometricLanglands.Conventions.Misc
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

universe v u

open CategoryTheory MonoidalCategory Limits Simplicial

namespace CategoryTheory.TannakianLocalSystem

variable {e : Type*} [Field e] {R₁ R₂ H : Type*}
  [Category* R₁] [Preadditive R₁] [Linear e R₁] [MonoidalCategory R₁] [SymmetricCategory R₁]
  [Category* R₂] [Preadditive R₂] [Linear e R₂] [MonoidalCategory R₂] [SymmetricCategory R₂]
  [Category* H] [Preadditive H] [Linear e H] [MonoidalCategory H] [SymmetricCategory H]

/-- A local system is monoidal: it sends the trivial representation to the unit of `H`. -/
theorem nonempty_obj_unit_iso (σ : TannakianLocalSystem e R₁ H) :
    Nonempty (σ.toFunctor.obj (𝟙_ R₁) ≅ 𝟙_ H) :=
  ⟨(Functor.Monoidal.εIso σ.toFunctor).symm⟩

/-- If `σ₁` is a reduction of `σ₂`, then `σ₂(V) ≅ σ₁(Res_φ V)` for every representation `V`. -/
theorem IsReduction.nonempty_iso {res : R₂ ⥤ R₁} [res.Braided] [res.Additive] [res.Linear e]
    [PreservesFiniteColimits res] {σ₁ : TannakianLocalSystem e R₁ H}
    {σ₂ : TannakianLocalSystem e R₂ H}
    (h : σ₁.IsReduction res σ₂) (V : R₂) :
    Nonempty (σ₁.toFunctor.obj (res.obj V) ≅ σ₂.toFunctor.obj V) := by
  obtain ⟨e, -⟩ := h
  exact ⟨e.app V⟩

/-- Degenerate case `φ = id`: `σ₁` is a reduction of `σ₂` along `𝟭` iff `σ₁` and `σ₂` are
monoidally isomorphic. -/
theorem isReduction_id_iff (σ₁ σ₂ : TannakianLocalSystem e R₁ H) :
    σ₁.IsReduction (𝟭 R₁) σ₂ ↔ ∃ e : σ₁.toFunctor ≅ σ₂.toFunctor, NatTrans.IsMonoidal e.hom := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨σ₁.toFunctor.leftUnitor.symm ≪≫ e, @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _
      σ₁.toFunctor.leftUnitor.inv _ _ _ e.hom inferInstance he⟩
  · rintro ⟨e, he⟩
    exact ⟨σ₁.toFunctor.leftUnitor ≪≫ e,
      NatTrans.IsMonoidal.comp (τ := σ₁.toFunctor.leftUnitor.hom) e.hom⟩

/-- Degenerate case: every local system is a reduction of itself along `𝟭`. -/
theorem isReduction_id_refl (σ : TannakianLocalSystem e R₁ H) : σ.IsReduction (𝟭 R₁) σ :=
  (isReduction_id_iff σ σ).2 ⟨Iso.refl _, NatTrans.IsMonoidal.id⟩

/-- Model (the fibre functor, the trivial `μ₂`-local system on a point, `H = Vect_ℚ`): the
forgetful functor `Rep_ℚ(μ₂) ⥤ Vect_ℚ`, `ℚ`-linear (`Action.forget_linear`), symmetric monoidal and
colimit-preserving. -/
noncomputable def fibreFunctor :
    TannakianLocalSystem ℚ (Action (ModuleCat.{0} ℚ) (Multiplicative (ZMod 2)))
      (ModuleCat.{0} ℚ) where
  toFunctor := Action.forget _ _

/-- The fibre functor sends a representation to its underlying vector space. -/
theorem fibreFunctor_obj (V : Action (ModuleCat.{0} ℚ) (Multiplicative (ZMod 2))) :
    fibreFunctor.toFunctor.obj V = V.V :=
  rfl

end CategoryTheory.TannakianLocalSystem

namespace CategoryTheory.SimplicialCategory

/-- Every left adjoint 1-morphism of `T^{ordn}` admits a right adjoint, so lies in `(Seq₁)^R`. -/
theorem admitsRightAdjoint_of_adjunction {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {s t : C} {l : s ⟶ t} {r : t ⟶ s}
    (adj : Bicategory.Adjunction (B := HomotopyBicategory.{v} C) (a := s) (b := t) l r) :
    admitsRightAdjoint C l :=
  Bicategory.IsLeftAdjoint.mk adj

/-- A vertex of `X.isoSubcomplex P` satisfies `P`. -/
private lemma prop_of_mem_isoSubcomplex {X : SSet.{u}} {P : X _⦋0⦌ → Prop} {x : X _⦋0⦌}
    (h : x ∈ (X.isoSubcomplex P).obj (Opposite.op ⦋0⦌)) : P x := by
  have hP := (h (SimplexCategory.σ 0)).1
  rwa [show X.δ 1 (X.map (SimplexCategory.σ 0).op x) = x from SSet.δ_comp_σ_succ_apply 0 x] at hP

/-- Non-instance: in `𝔠[Δ¹]`, the simplicial thickening of `[1]`, the vertex of `Maps(0, 1)` given
by the edge `0 ⟶ 1` is not in `((Seq₁)_Spc)^R`: a right adjoint would be a 1-morphism `1 ⟶ 0`. -/
theorem path_not_mem_seqOneSpcR :
    homEquiv' ({ as := 0 } : SimplicialThickening (Fin 2)) { as := 1 }
        ({ I := {0, 1} } : SimplicialThickening.Path (0 : Fin 2) 1) ∉
      (seqOneSpcR ({ as := 0 } : SimplicialThickening (Fin 2)) { as := 1 }).obj
        (Opposite.op ⦋0⦌) := by
  intro h
  have hP := prop_of_mem_isoSubcomplex h
  simp only [Equiv.symm_apply_apply] at hP
  obtain ⟨⟨⟨r, -⟩⟩⟩ := hP
  exact absurd (SimplicialThickening.Path.le (J := Fin 2) (i := 1) (j := 0) r) (by decide)

/-- Non-instance: in `𝔠[Δ¹]`, the vertex of `Maps(0, 1)` given by the edge `0 ⟶ 1` is not in
`((Seq₁)_Spc)^L`: a left adjoint would be a 1-morphism `1 ⟶ 0`. -/
theorem path_not_mem_seqOneSpcL :
    homEquiv' ({ as := 0 } : SimplicialThickening (Fin 2)) { as := 1 }
        ({ I := {0, 1} } : SimplicialThickening.Path (0 : Fin 2) 1) ∉
      (seqOneSpcL ({ as := 0 } : SimplicialThickening (Fin 2)) { as := 1 }).obj
        (Opposite.op ⦋0⦌) := by
  intro h
  have hP := prop_of_mem_isoSubcomplex h
  simp only [Equiv.symm_apply_apply] at hP
  obtain ⟨⟨⟨l, -⟩⟩⟩ := hP
  exact absurd (SimplicialThickening.Path.le (J := Fin 2) (i := 1) (j := 0) l) (by decide)

/-- Degenerate case: the identity vertex `𝟙 s` of `Maps(s, s)` lies in `((Seq₁)_Spc)^L` and in
`((Seq₁)_Spc)^R`: the identity is its own left and right adjoint. -/
theorem homEquiv'_id_mem_seqOneSpcL_and_seqOneSpcR {C : Type u} [Category.{v} C]
    [SimplicialCategory C] (s : C) :
    homEquiv' s s (𝟙 s) ∈ (seqOneSpcL s s).obj (Opposite.op ⦋0⦌) ∧
      homEquiv' s s (𝟙 s) ∈ (seqOneSpcR s s).obj (Opposite.op ⦋0⦌) := by
  have e : (sHom s s).δ 1 ((sHom s s).map (SimplexCategory.σ 0).op (homEquiv' s s (𝟙 s))) =
      homEquiv' s s (𝟙 s) :=
    SSet.δ_comp_σ_succ_apply 0 _
  constructor
  · intro f
    obtain rfl : f = SimplexCategory.σ 0 := Subsingleton.elim _ _
    refine ⟨?_, ⟨(SSet.Edge.InvStruct.invStructId _).ofEq rfl⟩⟩
    show admitsLeftAdjoint C ((homEquiv' s s).symm _)
    rw [e, Equiv.symm_apply_apply]
    exact Bicategory.IsRightAdjoint.mk (Bicategory.Adjunction.id (B := HomotopyBicategory.{v} C) s)
  · intro f
    obtain rfl : f = SimplexCategory.σ 0 := Subsingleton.elim _ _
    refine ⟨?_, ⟨(SSet.Edge.InvStruct.invStructId _).ofEq rfl⟩⟩
    show admitsRightAdjoint C ((homEquiv' s s).symm _)
    rw [e, Equiv.symm_apply_apply]
    exact Bicategory.IsLeftAdjoint.mk (Bicategory.Adjunction.id (B := HomotopyBicategory.{v} C) s)

/-- Passage to the adjoint separates `^R` from `^L`: for an adjunction `l ⊣ r` in `T^{ordn}`, the
vertex `l` lies in `((Seq₁)_Spc)^R` over `(s, t)` and the vertex `r` in `((Seq₁)_Spc)^L` over
`(t, s)`. -/
theorem mem_seqOneSpcR_and_mem_seqOneSpcL_of_adjunction {C : Type u} [Category.{v} C]
    [SimplicialCategory C] {s t : C} {l : s ⟶ t} {r : t ⟶ s}
    (adj : Bicategory.Adjunction (B := HomotopyBicategory.{v} C) (a := s) (b := t) l r) :
    homEquiv' s t l ∈ (seqOneSpcR s t).obj (Opposite.op ⦋0⦌) ∧
      homEquiv' t s r ∈ (seqOneSpcL t s).obj (Opposite.op ⦋0⦌) := by
  have e₁ : (sHom s t).δ 1 ((sHom s t).map (SimplexCategory.σ 0).op (homEquiv' s t l)) =
      homEquiv' s t l := SSet.δ_comp_σ_succ_apply 0 _
  have e₂ : (sHom t s).δ 1 ((sHom t s).map (SimplexCategory.σ 0).op (homEquiv' t s r)) =
      homEquiv' t s r := SSet.δ_comp_σ_succ_apply 0 _
  constructor
  · intro f
    obtain rfl : f = SimplexCategory.σ 0 := Subsingleton.elim _ _
    refine ⟨?_, ⟨(SSet.Edge.InvStruct.invStructId _).ofEq rfl⟩⟩
    show admitsRightAdjoint C ((homEquiv' s t).symm _)
    rw [e₁, Equiv.symm_apply_apply]
    exact Bicategory.IsLeftAdjoint.mk adj
  · intro f
    obtain rfl : f = SimplexCategory.σ 0 := Subsingleton.elim _ _
    refine ⟨?_, ⟨(SSet.Edge.InvStruct.invStructId _).ofEq rfl⟩⟩
    show admitsLeftAdjoint C ((homEquiv' t s).symm _)
    rw [e₂, Equiv.symm_apply_apply]
    exact Bicategory.IsRightAdjoint.mk adj

end CategoryTheory.SimplicialCategory

namespace AlgebraicGeometry.Scheme

open scoped Classical

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- The class `[x] = O(x)` of a point of codimension one in `Pic X = Div X / Prin X`. -/
noncomputable def pointClass (x : X) (hx : Order.coheight x = 1) :
    X.divisors ⧸ (principalDivisors X).addSubgroupOf X.divisors :=
  QuotientAddGroup.mk ⟨Function.locallyFinsuppWithin.single x 1, fun y hy => by
    rw [Function.locallyFinsuppWithin.single_apply] at hy
    split_ifs at hy with h <;> [exact h ▸ hx; exact absurd rfl hy]⟩

/-- Sign convention: `T_x` sends the indicator of the class `c` to the indicator of `c - [x]`
(a function supported on `Pic^d` goes to one supported on `Pic^{d-1}`). -/
theorem heckeOperatorAt_indicator (x : X) (hx : Order.coheight x = 1)
    (c L : X.divisors ⧸ (principalDivisors X).addSubgroupOf X.divisors) :
    heckeOperatorAt x hx (fun L' => if L' = c then (1 : ℤ) else 0) L =
      if L = c - pointClass x hx then 1 else 0 := by
  simp only [heckeOperatorAt, pointClass, eq_sub_iff_add_eq]

/-- Hecke operators at two points commute. -/
theorem heckeOperatorAt_comm {α : Type*} (x y : X) (hx : Order.coheight x = 1)
    (hy : Order.coheight y = 1)
    (F : X.divisors ⧸ (principalDivisors X).addSubgroupOf X.divisors → α) :
    heckeOperatorAt x hx (heckeOperatorAt y hy F) =
      heckeOperatorAt y hy (heckeOperatorAt x hx F) := by
  funext L
  simp only [heckeOperatorAt, add_right_comm]

/-- Degenerate case: `T_x` fixes constant functions. -/
theorem heckeOperatorAt_const (x : X) (hx : Order.coheight x = 1) {α : Type*} (a : α) :
    heckeOperatorAt x hx (fun _ : X.divisors ⧸ (principalDivisors X).addSubgroupOf X.divisors =>
      a) = fun _ => a :=
  rfl

end AlgebraicGeometry.Scheme

namespace GaugeTheory

/-- On `S²` (`π₁ = 1`) every `G`-local system is trivial: any two objects of `Loc_G` are
isomorphic. -/
theorem nonempty_hom_of_sphere (G : Type u) [Group G] (a b : LocalSystems PUnit.{u + 1} G) :
    Nonempty (a ⟶ b) := by
  obtain ⟨⟨⟩, ⟨ρ⟩⟩ := a
  obtain ⟨⟨⟩, ⟨σ⟩⟩ := b
  refine ⟨⟨(1 : G), ?_⟩⟩
  change (1 : G) • (⟨ρ⟩ : RepresentationVariety PUnit G) = ⟨σ⟩
  rw [one_smul]
  congr 1
  exact MonoidHom.ext fun γ => by rw [Subsingleton.elim γ 1, map_one, map_one]

variable {Γ G : Type u} [Group Γ] [Group G] {𝒱 : Type*} [Category* 𝒱]

/-- The isotropy acts on the tautological bundle through `V`: the arrow `g : g⁻¹ • ρ ⟶ ρ` of
`Loc_G` acts on the fibre `V` of `V_x` by `ρ_V(g)`. -/
theorem tautologicalBundle_map_homOfPair (V : Action 𝒱 G) (ρ : RepresentationVariety Γ G) (g : G) :
    (tautologicalBundle V).map (ActionCategory.homOfPair ρ g) = V.ρ g :=
  rfl

/-- The Hecke operator of `V` tensors the fibre at `ρ` with `V`: `(F ⊗ V_x)(ρ) = F(ρ) ⊗ V`. -/
theorem heckeOperator_obj_obj [MonoidalCategory 𝒱] (V : Action 𝒱 G)
    (F : LocalSystems Γ G ⥤ 𝒱) (ρ : LocalSystems Γ G) :
    ((heckeOperator V).obj F).obj ρ = F.obj ρ ⊗ V.V :=
  rfl

end GaugeTheory

namespace Subgroup

open Matrix

/-- The root subgroup `x_α(t) = [[1, t], [0, 1]]` of `SL₂(ℤ)`. -/
def slUpper : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℤ where
  toFun t := ⟨!![1, t.toAdd; 0, 1], by simp [Matrix.det_fin_two]⟩
  map_one' := Subtype.ext (show (!![1, (1 : Multiplicative ℤ).toAdd; 0, 1] :
    Matrix (Fin 2) (Fin 2) ℤ) = 1 by simp [Matrix.one_fin_two])
  map_mul' a b := Subtype.ext (show (!![1, (a * b).toAdd; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) =
    !![1, a.toAdd; 0, 1] * !![1, b.toAdd; 0, 1] by simp [add_comm])

/-- The root subgroup `x_{-α}(t) = [[1, 0], [t, 1]]` of `SL₂(ℤ)`. -/
def slLower : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℤ where
  toFun t := ⟨!![1, 0; t.toAdd, 1], by simp [Matrix.det_fin_two]⟩
  map_one' := Subtype.ext (show (!![1, 0; (1 : Multiplicative ℤ).toAdd, 1] :
    Matrix (Fin 2) (Fin 2) ℤ) = 1 by simp [Matrix.one_fin_two])
  map_mul' a b := Subtype.ext (show (!![1, 0; (a * b).toAdd, 1] : Matrix (Fin 2) (Fin 2) ℤ) =
    !![1, 0; a.toAdd, 1] * !![1, 0; b.toAdd, 1] by simp)

/-- The root subgroups of `SL₂`, `Φ = {α, -α}` with `α = 1` in the character lattice `ℤ`. -/
def slRoot (a : ℤ) : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℤ :=
  if a = 1 then slUpper else if a = -1 then slLower else 1

/-- `[[0, 1], [-1, 0]]`. -/
def slS : SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

/-- In `SL₂`, `n_α(1) = x_α(1) x_{-α}(-1) x_α(1) = [[0, 1], [-1, 0]]`, the Weyl element. -/
theorem titsElement_sl2 : titsElement slRoot 1 = slS := by
  have h₁ : slRoot 1 = slUpper := if_pos rfl
  have h₂ : slRoot (-1) = slLower := (if_neg (by decide)).trans (if_pos rfl)
  simp only [titsElement, h₁, h₂]
  exact Subtype.ext (show (!![1, 1; 0, 1] * !![1, 0; -1, 1] * !![1, 1; 0, 1] :
    Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 0] by norm_num [Matrix.mul_fin_two])

/-- `ρ(V) = W(SL₂, T) = ℤ/2` (`T(ℤ) = {±1}`, the centre): `n_α(1)` lies in `V` but not in
`H = V ∩ T`, and its square does, so it maps to the nontrivial element of `V/H`. -/
theorem titsElement_sl2_not_mem_torusPart :
    slS ∈ titsSubgroup {1, -1} slRoot ∧ slS ∉ titsTorusPart (center _) {1, -1} slRoot ∧
      slS * slS ∈ titsTorusPart (center _) {1, -1} slRoot := by
  have hS : slS ∈ titsSubgroup {1, -1} slRoot :=
    subset_closure ⟨1, by simp, titsElement_sl2⟩
  have hm : (!![0, 1; -1, 0] * !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
    rw [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨hS, fun h => ?_, mem_inf.2 ⟨mul_mem hS hS, mem_center_iff.2 fun g => ?_⟩⟩
  · have h₁ := congrArg (fun g : SpecialLinearGroup (Fin 2) ℤ => (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0)
      (mem_center_iff.1 (mem_inf.1 h).2 (slUpper (.ofAdd 1)))
    change (!![1, 1; 0, 1] * !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 =
      (!![0, 1; -1, 0] * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 at h₁
    norm_num [Matrix.mul_fin_two] at h₁
  · exact Subtype.ext (show (g : Matrix (Fin 2) (Fin 2) ℤ) * (!![0, 1; -1, 0] * !![0, 1; -1, 0]) =
      !![0, 1; -1, 0] * !![0, 1; -1, 0] * (g : Matrix (Fin 2) (Fin 2) ℤ) by rw [hm]; simp)

/-- `V ≤ N_G(T)` as soon as every `n_α(1)` normalises `T`. -/
theorem titsSubgroup_le_normalizer {G k M : Type*} [Group G] [Ring k] [AddGroup M]
    (T : Subgroup G) (Φ : Set M) (x : M → Multiplicative k →* G)
    (h : ∀ α ∈ Φ, titsElement x α ∈ normalizer (T : Set G)) :
    titsSubgroup Φ x ≤ normalizer (T : Set G) :=
  (closure_le _).2 fun _ ⟨α, hα, e⟩ => e ▸ h α hα

/-- Degenerate case `Φ = ∅` (a torus, `W = 1`): the Tits subgroup is trivial. -/
theorem titsSubgroup_empty {G k M : Type*} [Group G] [Ring k] [AddGroup M]
    (x : M → Multiplicative k →* G) : titsSubgroup (∅ : Set M) x = ⊥ := by
  rw [titsSubgroup, Set.image_empty, closure_empty]

end Subgroup

namespace GaugeTheory

/-- Model (a `SL₂(ℤ)`-local system on the circle, `π₁(S¹) = ℤ`): the representation sending the
generator to the monodromy `S = [[0, 1], [-1, 0]]` of order four. -/
def circleMonodromyS :
    RepresentationVariety (Multiplicative ℤ) (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  ⟨zpowersHom _ Subgroup.slS⟩

/-- The monodromy of `circleMonodromyS` around the generator is `S`, not `1`. -/
theorem circleMonodromyS_toHom_ofAdd_one :
    circleMonodromyS.toHom (.ofAdd 1) = Subgroup.slS := by
  simp [circleMonodromyS]

/-- The conjugation action: `(g • ρ)(γ) = g ρ(γ) g⁻¹`. -/
theorem RepresentationVariety.smul_toHom {Γ G : Type u} [Group Γ] [Group G] (g : G)
    (ρ : RepresentationVariety Γ G) (γ : Γ) : (g • ρ).toHom γ = g * ρ.toHom γ * g⁻¹ :=
  rfl

open MatrixGroups in
/-- Conjugate local systems are isomorphic in `Loc_G`: with `g = [[1, 1], [0, 1]]`, the arrow `g` of
`Loc_{SL₂(ℤ)}(S¹)` goes from `circleMonodromyS` to `g ρ g⁻¹`, a different homomorphism
(`g S g⁻¹ ≠ S`). -/
theorem nonempty_hom_circleMonodromyS_conj :
    (⟨(MulAut.conj (Subgroup.slUpper (.ofAdd 1))).toMonoidHom.comp circleMonodromyS.toHom⟩ :
        RepresentationVariety (Multiplicative ℤ) SL(2, ℤ)) ≠ circleMonodromyS ∧
      Nonempty (ActionCategory.objEquiv SL(2, ℤ) _ circleMonodromyS ⟶
        ActionCategory.objEquiv SL(2, ℤ) _
          ⟨(MulAut.conj (Subgroup.slUpper (.ofAdd 1))).toMonoidHom.comp
            circleMonodromyS.toHom⟩) := by
  refine ⟨fun h => ?_, ⟨⟨Subgroup.slUpper (.ofAdd 1), rfl⟩⟩⟩
  have h₁ := congrArg (fun ρ : RepresentationVariety (Multiplicative ℤ)
      (Matrix.SpecialLinearGroup (Fin 2) ℤ) => ρ.toHom (.ofAdd 1) * Subgroup.slUpper (.ofAdd 1)) h
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    inv_mul_cancel_right, circleMonodromyS_toHom_ofAdd_one] at h₁
  have h₂ := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
    (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h₁
  change (!![1, 1; 0, 1] * !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 =
    (!![0, 1; -1, 0] * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 at h₂
  norm_num [Matrix.mul_fin_two] at h₂

end GaugeTheory

namespace LinearMap

variable {R A A' : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid A']
  [Module R A']

/-- The defining duality: `⟨gysin y, a⟩_X = ⟨y, r a⟩_D`. -/
theorem gysin_apply_apply {B B' : Type*} [AddCommMonoid B] [Module R B] [AddCommMonoid B']
    [Module R B'] (r : A →ₗ[R] B) (eD : B' ≃ₗ[R] Module.Dual R B) (eX : A' ≃ₗ[R] Module.Dual R A)
    (y : B') (a : A) : eX (gysin r eD eX y) a = eD y (r a) := by
  simp [gysin]

/-- Degenerate case `D = X`: the Gysin map of the identity restriction is the identity. -/
theorem gysin_id (e : A' ≃ₗ[R] Module.Dual R A) : gysin LinearMap.id e e = LinearMap.id :=
  LinearMap.ext fun _ => e.injective (LinearMap.ext fun _ => gysin_apply_apply _ _ _ _ _)

end LinearMap

namespace GradedRing

open MvPolynomial

/-- `H^*(ℙ^∞) = ℚ[h]`, `h` in degree 2. -/
noncomputable local instance : GradedAlgebra
    (weightedHomogeneousSubmodule ℚ (fun _ : Unit => (2 : ℕ))) :=
  weightedGradedAlgebra ℚ _

/-- On `H^*(ℙ^∞) = ℚ[h]`, cup product with `c₁(O(1)) = h` sends `1 ∈ H^0` to `h ∈ H^2`. -/
theorem cupFirstChern_one :
    (cupFirstChern (weightedHomogeneousSubmodule ℚ (fun _ : Unit => (2 : ℕ)))
      ⟨X (), isWeightedHomogeneous_X (R := ℚ) _ ()⟩ 0 ⟨1, SetLike.GradedOne.one_mem⟩ :
        MvPolynomial Unit ℚ) = X () := by
  simp [cupFirstChern]

/-- Cupping twice with `c` is cupping with `c²`. -/
theorem cupFirstChern_cupFirstChern {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [SetLike.GradedMonoid 𝒜] (c : 𝒜 2) (i : ℕ) (a : 𝒜 i) :
    (cupFirstChern 𝒜 c (i + 2) (cupFirstChern 𝒜 c i a) : A) = a * (c : A) ^ 2 := by
  simp [cupFirstChern, pow_two, mul_assoc]

end GradedRing
