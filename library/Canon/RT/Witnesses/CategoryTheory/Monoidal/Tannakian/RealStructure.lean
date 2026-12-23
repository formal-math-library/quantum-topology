import Canon.CategoryTheory.Monoidal.Tannakian.RealStructure
import Canon.CategoryTheory.Monoidal.Tannakian.RealStructure.Sanity
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Action.Limits

namespace RT.Witnesses.CategoryTheory.Monoidal.Tannakian.RealStructure

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.Limits

section Restrict

variable {G H : Type} [Monoid G] [Monoid H]

/-- Restriction `f^* : Rep_ℂ(H) ⥤ Rep_ℂ(G)` along a monoid hom `f : G →* H` (`Action.res`,
spelled out reducibly so that `(f^* X).V` is `X.V` syntactically). -/
abbrev restrict (f : G →* H) : Action (ModuleCat.{0} ℂ) H ⥤ Action (ModuleCat.{0} ℂ) G where
  obj M := ⟨M.V, M.ρ.comp f⟩
  map p := ⟨p.hom, fun g => p.comm (f g)⟩

@[simp]
lemma restrict_map_hom (f : G →* H) {X Y : Action (ModuleCat.{0} ℂ) H} (p : X ⟶ Y) :
    ((restrict f).map p).hom = p.hom := rfl

/-- Restriction along a monoid hom is strictly monoidal. -/
noncomputable instance restrictMonoidal (f : G →* H) : (restrict f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Action.mkIso (Iso.refl _) (fun _ => rfl)
      μIso := fun _ _ => Action.mkIso (Iso.refl _) (fun _ => rfl)
      μIso_hom_natural_left := fun _ _ => by apply Action.Hom.ext; simp
      μIso_hom_natural_right := fun _ _ => by apply Action.Hom.ext; simp
      associativity := fun _ _ _ => by apply Action.Hom.ext; simp
      left_unitality := fun _ => by apply Action.Hom.ext; simp
      right_unitality := fun _ => by apply Action.Hom.ext; simp }

@[simp]
lemma restrict_ε_hom (f : G →* H) : (Functor.LaxMonoidal.ε (restrict f)).hom = 𝟙 _ := rfl

@[simp]
lemma restrict_μ_hom (f : G →* H) (X Y : Action (ModuleCat.{0} ℂ) H) :
    (Functor.LaxMonoidal.μ (restrict f) X Y).hom = 𝟙 _ := rfl

@[simp]
lemma restrict_η_hom (f : G →* H) : (Functor.OplaxMonoidal.η (restrict f)).hom = 𝟙 _ := rfl

@[simp]
lemma restrict_δ_hom (f : G →* H) (X Y : Action (ModuleCat.{0} ℂ) H) :
    (Functor.OplaxMonoidal.δ (restrict f) X Y).hom = 𝟙 _ := rfl

/-- Restriction along a monoid hom is a symmetric (braided) tensor functor. -/
noncomputable instance restrictBraided (f : G →* H) : (restrict f).Braided where
  braided _ _ := by apply Action.Hom.ext; simp

/-- Restriction along a monoid hom is `ℂ`-linear. -/
instance restrictLinear (f : G →* H) : (restrict f).Linear ℂ :=
  inferInstanceAs ((Action.res (ModuleCat.{0} ℂ) f).Linear ℂ)

/-- Restriction along a monoid hom is additive. -/
instance restrictAdditive (f : G →* H) : (restrict f).Additive :=
  inferInstanceAs ((Action.res (ModuleCat.{0} ℂ) f).Additive)

end Restrict

section Involution

variable {G : Type} [Group G]

/-- Restriction along a monoid isomorphism is an equivalence (so it is exact). -/
instance restrictIsEquivalence (a : G ≃* G) : (restrict a.toMonoidHom).IsEquivalence :=
  (Action.resEquiv (ModuleCat.{0} ℂ) a).isEquivalence_functor

/-- `a^* a^* ≅ 1` for an involutive automorphism `a`. -/
noncomputable def resInvIso (a : G ≃* G) (ha : ∀ g, a (a g) = g) :
    restrict a.toMonoidHom ⋙ restrict a.toMonoidHom ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => Action.mkIso (Iso.refl X.V) (fun g => by simp [ha])) (by
    intros; apply Action.Hom.ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)

@[simp]
lemma resInvIso_hom_app_hom (a : G ≃* G) (ha : ∀ g, a (a g) = g) (X : Action (ModuleCat ℂ) G) :
    ((resInvIso a ha).hom.app X).hom = 𝟙 _ := rfl

@[simp]
lemma resInvIso_inv_app_hom (a : G ≃* G) (ha : ∀ g, a (a g) = g) (X : Action (ModuleCat ℂ) G) :
    ((resInvIso a ha).inv.app X).hom = 𝟙 _ := rfl

/-- `b^* a^* ≅ a^* b^*` for commuting automorphisms `a`, `b`. -/
noncomputable def resCommIso (a b : G ≃* G) (hab : ∀ g, a (b g) = b (a g)) :
    restrict a.toMonoidHom ⋙ restrict b.toMonoidHom ≅
      restrict b.toMonoidHom ⋙ restrict a.toMonoidHom :=
  NatIso.ofComponents (fun X => Action.mkIso (Iso.refl X.V) (fun g => by simp [hab])) (by
    intros; apply Action.Hom.ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)

@[simp]
lemma resCommIso_hom_app_hom (a b : G ≃* G) (hab : ∀ g, a (b g) = b (a g))
    (X : Action (ModuleCat ℂ) G) : ((resCommIso a b hab).hom.app X).hom = 𝟙 _ := rfl

@[simp]
lemma resCommIso_inv_app_hom (a b : G ≃* G) (hab : ∀ g, a (b g) = b (a g))
    (X : Action (ModuleCat ℂ) G) : ((resCommIso a b hab).inv.app X).hom = 𝟙 _ := rfl

/-- The `ℂ`-linear tensor involution `a^*` of `Rep_ℂ(G)` induced by an involutive automorphism
`a` of `G`. -/
noncomputable def resInvolution (a : G ≃* G) (ha : ∀ g, a (a g) = g) :
    TensorInvolution ℂ (RingHom.id ℂ) (Action (ModuleCat.{0} ℂ) G) where
  toFunctor := restrict a.toMonoidHom
  map_smul _ _ := rfl
  iso := resInvIso a ha
  isMonoidal_iso := ⟨by apply Action.Hom.ext; rfl, fun X Y => by
    apply Action.Hom.ext
    change 𝟙 (X.V ⊗ Y.V) = (𝟙 X.V ⊗ₘ 𝟙 Y.V) ≫ 𝟙 _
    simp⟩
  iso_hom_app_obj _ := rfl

/-- Two commuting involutions `a^*`, `b^*` of `Rep_ℂ(G)` commute, with `κ = 1`. -/
noncomputable def resCommutation (a b : G ≃* G) (ha : ∀ g, a (a g) = g)
    (hb : ∀ g, b (b g) = g) (hab : ∀ g, a (b g) = b (a g)) :
    (resInvolution a ha).Commutation (resInvolution b hb) where
  κ := resCommIso b a (fun g => (hab g).symm)
  isMonoidal_κ := ⟨by apply Action.Hom.ext; rfl, fun X Y => by
    apply Action.Hom.ext
    change 𝟙 (X.V ⊗ Y.V) = (𝟙 X.V ⊗ₘ 𝟙 Y.V) ≫ 𝟙 _
    simp⟩
  first_eq_middle _ := by apply Action.Hom.ext; simp [resInvolution]
  second_eq_middle _ := by apply Action.Hom.ext; simp [resInvolution]

variable {ι : Type} (a : ι → G ≃* G) (ha : ∀ i g, a i (a i g) = g)
  (hc : ∀ i j g, a i (a j g) = a j (a i g))

/-- The family `v_i = a_i^*` of `Rep_ℂ(G)` for pairwise commuting involutions `a_i` of `G`. -/
noncomputable def resFamily : InvolutionFamily ι (Action (ModuleCat.{0} ℂ) G) where
  v i := restrict (a i).toMonoidHom
  laxMonoidal _ := inferInstance
  e i := resInvIso (a i) (ha i)
  κ i j := resCommIso (a i) (a j) (hc i j)

/-- The canonical `v`-structure `ψ_i = 1` of the forgetful fibre functor `ω : Rep_ℂ(G) ⥤ Vect_ℂ`
from `v = (a_i^*)` to the trivial `v` on `Vect_ℂ`. -/
noncomputable def forgetVStructure :
    (Action.forget (ModuleCat.{0} ℂ) G).VStructure (resFamily a ha hc)
      (InvolutionFamily.trivial ι (ModuleCat.{0} ℂ)) where
  ψ _ := NatIso.ofComponents (fun X => Iso.refl X.V)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  isMonoidal_ψ _ := ⟨rfl, fun X Y => by
    change 𝟙 (X.V ⊗ Y.V) = (𝟙 X.V ⊗ₘ 𝟙 Y.V) ≫ 𝟙 _
    simp⟩
  map_e _ X := by
    change 𝟙 X.V = 𝟙 X.V ≫ 𝟙 X.V ≫ 𝟙 X.V
    simp
  comm _ _ _ _ := rfl

/-- The Cartan datum `η = 1 : τ^* ≅ σ^* ⋙ C^*` of the family `v_i = a_i^*` when `τ = σ C`
pointwise (`a 2 g = a 1 (a 0 g)`). -/
noncomputable def resCartan (a : Fin 3 → G ≃* G) (ha : ∀ i g, a i (a i g) = g)
    (hc : ∀ i j g, a i (a j g) = a j (a i g)) (hτ : ∀ g, a 2 g = a 1 (a 0 g)) :
    (resFamily a ha hc).Cartan where
  η := NatIso.ofComponents (fun X => Action.mkIso (Iso.refl X.V) (fun g => by
      change 𝟙 X.V ≫ X.ρ (a 2 g) = X.ρ (a 1 (a 0 g)) ≫ 𝟙 X.V
      rw [hτ]; simp)) (by
    intros; apply Action.Hom.ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)

end Involution

section Torus

/-- The finite torus `μ₃ × μ₃`. -/
abbrev G₀ : Type := Multiplicative (ZMod 3) × Multiplicative (ZMod 3)

/-- The three commuting involutions `C = inversion`, `σ = swap`, `τ = C σ` of `G₀`. -/
def cartanAut : Fin 3 → G₀ ≃* G₀ :=
  ![MulEquiv.inv G₀, MulEquiv.prodComm, MulEquiv.prodComm.trans (MulEquiv.inv G₀)]

lemma cartanAut_involutive (i : Fin 3) (g : G₀) : cartanAut i (cartanAut i g) = g := by
  fin_cases i <;> simp [cartanAut]

lemma cartanAut_comm (i j : Fin 3) (g : G₀) :
    cartanAut i (cartanAut j g) = cartanAut j (cartanAut i g) := by
  fin_cases i <;> fin_cases j <;> simp [cartanAut]

/-- The Cartan involution `C = inversion` of `G₀` is not the identity. -/
lemma cartanAut_zero_ne_refl : cartanAut 0 ≠ MulEquiv.refl G₀ := by
  intro h
  have := congrArg (fun e : G₀ ≃* G₀ => e (Multiplicative.ofAdd 1, 1)) h
  revert this
  decide

/-- Model: the Cartan involution `C^*` of `Rep_ℂ(μ₃ × μ₃)`, `(V, ρ) ↦ (V, g ↦ ρ(g⁻¹))`, a
`ℂ`-linear exact symmetric tensor involution induced by the involution `g ↦ g⁻¹` of the torus
(Simpson §6, p. 72: an involution of `G` gives an involution of `Rep(G)`). -/
noncomputable def cartanInvolution :
    TensorInvolution ℂ (RingHom.id ℂ) (Action (ModuleCat.{0} ℂ) G₀) :=
  resInvolution (cartanAut 0) (cartanAut_involutive 0)

/-- Model: the involution `σ^*` of `Rep_ℂ(μ₃ × μ₃)` induced by the swap of factors. -/
noncomputable def swapInvolution :
    TensorInvolution ℂ (RingHom.id ℂ) (Action (ModuleCat.{0} ℂ) G₀) :=
  resInvolution (cartanAut 1) (cartanAut_involutive 1)

/-- Model: the Cartan involution and the swap of `Rep_ℂ(μ₃ × μ₃)` commute (`κ = 1`); the
composite `C^* σ^*` is the involution induced by `τ = C σ`. -/
noncomputable def cartanSwapCommutation : cartanInvolution.Commutation swapInvolution :=
  resCommutation (cartanAut 0) (cartanAut 1) (cartanAut_involutive 0) (cartanAut_involutive 1)
    (cartanAut_comm 0 1)

/-- Model: the triple `v = (C, σ, τ = C σ)` of involutions of `Rep_ℂ(μ₃ × μ₃)`, `κ_{ij} = 1`
(Simpson p. 87, `ι = Fin 3`). -/
noncomputable def cartanFamily : InvolutionFamily (Fin 3) (Action (ModuleCat.{0} ℂ) G₀) :=
  resFamily cartanAut cartanAut_involutive cartanAut_comm

/-- Model: the forgetful fibre functor `ω : Rep_ℂ(μ₃ × μ₃) ⥤ Vect_ℂ` with its canonical
`v`-structure `ψ_i = 1` for `v = (C, σ, τ)` on `Rep` and the trivial `v` on `Vect_ℂ`
(Simpson p. 87). -/
noncomputable def forgetCartanVStructure :
    (Action.forget (ModuleCat.{0} ℂ) G₀).VStructure cartanFamily
      (InvolutionFamily.trivial (Fin 3) (ModuleCat.{0} ℂ)) :=
  forgetVStructure cartanAut cartanAut_involutive cartanAut_comm

lemma cartanAut_two (g : G₀) : cartanAut 2 g = cartanAut 1 (cartanAut 0 g) := by
  simp [cartanAut]

/-- The Cartan datum `η = 1 : τ^* ≅ σ^* ⋙ C^*` of `v = (C, σ, τ)` on `Rep_ℂ(μ₃ × μ₃)`,
identifying the involution induced by `τ = C σ` with the composite of those induced by `C` and
`σ` (Simpson p. 87: `τ = Cσ`). -/
noncomputable def cartanEta : cartanFamily.Cartan :=
  resCartan cartanAut cartanAut_involutive cartanAut_comm cartanAut_two

/-- The canonical `v`-structure of the forgetful fibre functor of `Rep_ℂ(μ₃ × μ₃)` is Cartan
along `cartanEta` and the trivial Cartan datum of `Vect_ℂ`. -/
theorem forgetCartanVStructure_isCartan :
    forgetCartanVStructure.IsCartan cartanEta (RealStructureSanity.trivialCartan _) := fun X => by
  change 𝟙 X.V ≫ 𝟙 X.V ≫ 𝟙 X.V = 𝟙 X.V ≫ 𝟙 X.V
  simp

end Torus

end RT.Witnesses.CategoryTheory.Monoidal.Tannakian.RealStructure
