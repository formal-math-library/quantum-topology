import Canon.RepresentationTheory.GeometricLanglands.Satake.Fusion
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

universe w v₁ u₁ u

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] (e : 𝟭 C ⟶ 𝟭 C) (he : e ≫ e = e)

/-- If the first factor is even (`e_M = 0`), the modified constraint is the fusion constraint.
Catalogue: nt-def-modified-commutativity-constraint-for-geometric-satake. -/
theorem modifiedBraiding_hom_of_even_left [MonoidalPreadditive C] {X Y : C} (hX : e.app X = 0) :
    (modifiedBraiding e he X Y).hom = (β_ X Y).hom := by
  simp only [modifiedBraiding, hX, MonoidalPreadditive.zero_tensor, smul_zero,
    sub_zero, Category.id_comp]

/-- If the second factor is even (`e_N = 0`), the modified constraint is the fusion constraint.
Catalogue: nt-def-modified-commutativity-constraint-for-geometric-satake. -/
theorem modifiedBraiding_hom_of_even_right [MonoidalPreadditive C] {X Y : C} (hY : e.app Y = 0) :
    (modifiedBraiding e he X Y).hom = (β_ X Y).hom := by
  simp only [modifiedBraiding, hY, MonoidalPreadditive.tensor_zero, smul_zero,
    sub_zero, Category.id_comp]

/-- If both factors are odd (`e_M = 𝟙`, `e_N = 𝟙`), the modified constraint is `−β_{M,N}`.
Catalogue: nt-def-modified-commutativity-constraint-for-geometric-satake. -/
theorem modifiedBraiding_hom_of_odd_odd {X Y : C} (hX : e.app X = 𝟙 X) (hY : e.app Y = 𝟙 Y) :
    (modifiedBraiding e he X Y).hom = -(β_ X Y).hom := by
  simp only [modifiedBraiding, hX, hY, Functor.id_obj, id_tensorHom_id, Preadditive.sub_comp,
    Preadditive.nsmul_comp, Category.id_comp]
  abel

end CategoryTheory

namespace AlgebraicGeometry.BeilinsonDrinfeld

open HopfAlgebra
open scoped BeilinsonDrinfeld

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  {C I : Type u} {n : ℕ} (p : I → Fin n)

/-- With no level (`N̂ = ∅`) and every leg variable, `Gr_I^α` is `Gr_I^{(I₁,…,I_n)}` over `X^I`.
Catalogue: nt-con-twisted-satake-sheaves-with-some-legs-fixed-at-unramified-pl. -/
theorem legLocus_empty_none :
    legLocus k H (∅ : Set C) p (fun _ => none) = {z | z.2 ∈ fibre k H z.1 p} := by
  ext z
  simp only [legLocus, legSpace, Set.compl_empty, Set.mem_univ, implies_true, true_and,
    Set.mem_ofPred_eq]

variable {k H p} {N : Set C} {α : I → Option ↥Nᶜ}

/-- A variable leg (`α(i) = ⋆`) of a point of `Gr_I^α` lies outside `N̂`.
Catalogue: nt-con-twisted-satake-sheaves-with-some-legs-fixed-at-unramified-pl. -/
theorem legLocus_variable_leg {z : Σ x : I → C, Chains k H x n} (hz : z ∈ legLocus k H N p α)
    {i : I} (hi : α i = none) : z.1 i ∉ N := by
  have h := hz.1 i
  rw [hi] at h
  exact h

/-- A leg fixed at `v` (`α(i) = v`) of a point of `Gr_I^α` is the place `v`.
Catalogue: nt-con-twisted-satake-sheaves-with-some-legs-fixed-at-unramified-pl. -/
theorem legLocus_fixed_leg {z : Σ x : I → C, Chains k H x n} (hz : z ∈ legLocus k H N p α)
    {i : I} {v : ↥Nᶜ} (hi : α i = some v) : z.1 i = v.1 := by
  have h := hz.1 i
  rw [hi] at h
  exact h

/-- `X(α(i)) ⊆ X(⋆) = X ∖ N̂`: a fixed leg sits at a place outside the level.
Catalogue: nt-con-twisted-satake-sheaves-with-some-legs-fixed-at-unramified-pl. -/
theorem legSpace_subset_none (a : Option ↥Nᶜ) : legSpace N a ⊆ legSpace N none := by
  rcases a with _ | ⟨v, hv⟩
  · simp_all only [legSpace, Std.le_refl]
  · simp_all only [legSpace, Set.singleton_subset_iff]

/-- `Gr_I^{(I₁,…,I_n),α} ⊆ Gr_I^{(I₁,…,I_n)}|_{(X ∖ N̂)^I}`, the locus with every leg variable.
Catalogue: nt-con-twisted-satake-sheaves-with-some-legs-fixed-at-unramified-pl. -/
theorem legLocus_subset_none : legLocus k H N p α ⊆ legLocus k H N p fun _ => none := by
  intro z hz
  have h : ∀ i x, x ∈ legSpace N (α i) → x ∈ legSpace N none :=
    fun i => legSpace_subset_none (α i)
  simp only [legLocus, Set.mem_ofPred_eq] at hz ⊢
  aesop

/-- The identity of `G(O)` acts trivially on `Gr_I^α`.
Catalogue: nt-con-twisted-satake-sheaves-with-some-legs-fixed-at-unramified-pl. -/
theorem legAction_one (z : legLocus k H N p α) : legAction k H N p α ⟨1, z⟩ = z := by
  obtain ⟨⟨x, c⟩, hz⟩ := z
  apply Subtype.ext
  show (⟨x, fun y j => (1 : C → ArcGroup k H k) y.1 • c y j⟩ : Σ x, Chains k H x n) = ⟨x, c⟩
  rw [Sigma.mk.injEq]
  exact ⟨rfl, heq_of_eq (funext fun y => funext fun j => one_smul (ArcGroup k H k) (c y j))⟩

/-- The action is a left action: `(g h) · z = g · (h · z)`.
Catalogue: nt-con-twisted-satake-sheaves-with-some-legs-fixed-at-unramified-pl. -/
theorem legAction_mul (g h : C → ArcGroup k H k) (z : legLocus k H N p α) :
    legAction k H N p α ⟨g * h, z⟩ = legAction k H N p α ⟨g, legAction k H N p α ⟨h, z⟩⟩ := by
  obtain ⟨⟨x, c⟩, hz⟩ := z
  apply Subtype.ext
  show (⟨x, fun y j => (g * h) y.1 • c y j⟩ : Σ x, Chains k H x n) =
    ⟨x, fun y j => g y.1 • h y.1 • c y j⟩
  rw [Sigma.mk.injEq]
  exact ⟨rfl, heq_of_eq (funext fun y => funext fun j => mul_smul (g y.1) (h y.1) (c y j))⟩

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] {G : SplitReductiveGroup k H ι X Y} {b : G.rootDatum.Base} [Fintype I]
  [DecidableEq C]

variable (k H G b N p α) in
/-- The zero representation has empty support: `Gr_{I,0}^α = ∅`.
Catalogue: nt-con-twisted-satake-sheaves-with-some-legs-fixed-at-unramified-pl. -/
theorem legSchubertLocus_zero : legSchubertLocus k H G b N p α 0 = ∅ := by
  ext z
  simp only [legSchubertLocus, schubertFibreOfRep, Finsupp.support_zero, Finset.notMem_empty,
    Set.iUnion_of_empty, Set.iUnion_empty, Set.mem_empty_iff_false, Set.ofPred_false]

/-- For `W = ⊗ᵢ V_{ωᵢ}` (weight `ω` with multiplicity one), `Gr_{I,W}^α` is `Gr_{I,ω}^α`.
Catalogue: nt-con-twisted-satake-sheaves-with-some-legs-fixed-at-unramified-pl. -/
theorem legSchubertLocus_single (ω : I → Y) :
    legSchubertLocus k H G b N p α (Finsupp.single ω 1) =
      {z | z.1.2 ∈ schubertFibre k H G b z.1.1 p ω} := by
  ext z
  simp only [legSchubertLocus, schubertFibreOfRep, ne_eq, one_ne_zero, not_false_eq_true,
    Finsupp.support_single, Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Set.mem_ofPred_eq]

variable {F : ShriekSheafFormalism.{w} (Type u)} {E : Type u} [Field E]
  {LG : Option ↥Nᶜ → Type u} [∀ a, Group (LG a)] {ι : ∀ v : ↥Nᶜ, LG (some v) →* LG none}
  {S₀ : FDRep E (I → LG none) ⥤ F.D (legLocus k H N p fun _ => none)}
  {T : Type u} [CommGroup T] {τ : (I → T) →* ∀ i, LG (α i)} {χ : Y → T →* Eˣ}
  {weights : FDRep E (∀ i, LG (α i)) → (I → Y) →₀ ℕ}
  {perv : ObjectProperty (F.D (legLocus k H N p α))} {shift : ℤ}

/-- No twisted Satake sheaves exist for an `α` that is not constant on some part `I_j`.
Catalogue: nt-con-twisted-satake-sheaves-with-some-legs-fixed-at-unramified-pl. -/
theorem TwistedSatakeSheaves.isEmpty_of_not_constant (h : ∃ i i', p i = p i' ∧ α i ≠ α i') :
    IsEmpty (TwistedSatakeSheaves k H G b N p α F E LG ι S₀ T τ χ weights perv shift) :=
  ⟨fun S => by
    obtain ⟨i, i', hp, hne⟩ := h
    exact hne (S.constant_on_parts i i' hp)⟩

/-- A representation with no weights has `S(W)` extended by zero from the empty set.
Catalogue: nt-con-twisted-satake-sheaves-with-some-legs-fixed-at-unramified-pl. -/
theorem TwistedSatakeSheaves.exists_iso_of_weights_eq_zero
    (S : TwistedSatakeSheaves k H G b N p α F E LG ι S₀ T τ χ weights perv shift)
    (W : FDRep E (∀ i, LG (α i))) (hW : weights W = 0) :
    ∃ M : F.D (∅ : Set (legLocus k H N p α)), Nonempty ((F.pushShriek (TypeCat.ofHom
      (Subtype.val : (∅ : Set (legLocus k H N p α)) → _))).obj M ≅ S.functor.obj W) := by
  obtain ⟨e⟩ := S.supported W
  rw [hW, legSchubertLocus_zero] at e
  exact ⟨_, ⟨e⟩⟩

/-- Two families of twisted Satake sheaves with the same untwisted `S₀` agree on every restricted
representation `Res_ι W'`: both are `i^*S₀(W')`.
Catalogue: nt-con-twisted-satake-sheaves-with-some-legs-fixed-at-unramified-pl. -/
theorem TwistedSatakeSheaves.nonempty_iso_res
    (S S' : TwistedSatakeSheaves k H G b N p α F E LG ι S₀ T τ χ weights perv shift)
    (W' : FDRep E (I → LG none)) :
    Nonempty (S.functor.obj ((Action.res _ (MonoidHom.piMap fun i =>
      Option.rec (motive := fun a => LG a →* LG none) (MonoidHom.id _) ι (α i))).obj W') ≅
      S'.functor.obj ((Action.res _ (MonoidHom.piMap fun i =>
        Option.rec (motive := fun a => LG a →* LG none) (MonoidHom.id _) ι (α i))).obj W')) :=
  ⟨S.restriction.app W' ≪≫ (S'.restriction.app W').symm⟩

end AlgebraicGeometry.BeilinsonDrinfeld

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u₁} [Category.{v₁} C] {F : ShriekSheafFormalism.{w} C}

/-- `F₁` is unique when `j^*` is faithful on `Hom(Frob₁^*S, S)` (as for an intersection complex).
Catalogue: nt-not-frobenius-comparison-isomorphism-f1-for-the-satake-sheaf-on. -/
theorem FrobeniusComparison.iso_eq {Z U : C} {j : U ⟶ Z} {frob : Z ⟶ Z} {frobU : U ⟶ U}
    {hcomm : frobU ≫ j = j ≫ frob} {S : F.D Z} {r : (F.pull j).obj S ≅ 𝟙_ (F.D U)}
    (φ ψ : F.FrobeniusComparison j frob frobU hcomm r)
    (hj : ∀ f g : (F.pull frob).obj S ⟶ S, (F.pull j).map f = (F.pull j).map g → f = g) :
    φ.iso = ψ.iso :=
  Iso.ext (hj _ _ (φ.restrict.trans ψ.restrict.symm))

/-- On the open stratum itself (`j = 𝟙`), `F₁` is unique.
Catalogue: nt-not-frobenius-comparison-isomorphism-f1-for-the-satake-sheaf-on. -/
theorem FrobeniusComparison.iso_eq_of_open {Z : C} {frob : Z ⟶ Z}
    {hcomm : frob ≫ 𝟙 Z = 𝟙 Z ≫ frob} {S : F.D Z} {r : (F.pull (𝟙 Z)).obj S ≅ 𝟙_ (F.D Z)}
    (φ ψ : F.FrobeniusComparison (𝟙 Z) frob frob hcomm r) : φ.iso = ψ.iso := by
  refine φ.iso_eq ψ fun f g h => ?_
  have hf := (F.pullId Z).hom.naturality f
  have hg := (F.pullId Z).hom.naturality g
  simp only [Functor.id_map] at hf hg
  rw [← cancel_epi ((F.pullId Z).hom.app _), ← hf, ← hg, h]

/-- On the open stratum itself (`j = 𝟙`), `F₁` exists: `𝟙^* ≅ 𝟭` is fully faithful and the
prescribed restriction is an isomorphism.
Catalogue: nt-not-frobenius-comparison-isomorphism-f1-for-the-satake-sheaf-on. -/
theorem FrobeniusComparison.nonempty_of_open {Z : C} {frob frobU : Z ⟶ Z}
    (hcomm : frobU ≫ 𝟙 Z = 𝟙 Z ≫ frob) {S : F.D Z} (r : (F.pull (𝟙 Z)).obj S ≅ 𝟙_ (F.D Z)) :
    Nonempty (F.FrobeniusComparison (𝟙 Z) frob frobU hcomm r) := by
  have hff : (F.pull (𝟙 Z)).FullyFaithful :=
    (Functor.FullyFaithful.id _).ofIso (F.pullId Z).symm
  let φ : (F.pull (𝟙 Z)).obj ((F.pull frob).obj S) ≅ (F.pull (𝟙 Z)).obj S :=
    (F.pullComp (𝟙 Z) frob).symm.app S ≪≫ eqToIso (by rw [hcomm]) ≪≫
      (F.pullComp frobU (𝟙 Z)).app S ≪≫ (F.pull frobU).mapIso r ≪≫
      (Functor.Monoidal.εIso (F.pull frobU)).symm ≪≫ r.symm
  exact ⟨⟨hff.preimageIso φ, hff.map_preimage φ.hom⟩⟩

end CategoryTheory.ShriekSheafFormalism

namespace FusionSanity

/-- Sheaves of `ℚ`-vector spaces on the discrete space `X`. -/
abbrev Sh (X : Type) : Type 1 := Discrete (ULift.{1} X) ⥤ ModuleCat.{0} ℚ

/-- The map of index categories induced by `f : X → Y`. -/
def pullIdx {X Y : Type} (f : X → Y) : Discrete (ULift.{1} X) ⥤ Discrete (ULift.{1} Y) :=
  Discrete.functor fun x => ⟨⟨f x.down⟩⟩

/-- `f^*M = M ∘ f`. -/
abbrev shPull {X Y : Type} (f : X → Y) : Sh Y ⥤ Sh X :=
  (Functor.whiskeringLeft _ _ _).obj (pullIdx f)

/-- `(f_!M)_y = ⊕_{f x = y} M_x`. -/
def shPush {X Y : Type} (f : X → Y) : Sh X ⥤ Sh Y where
  obj M := Discrete.functor fun y => ∐ fun x : {x : X // f x = y.down} => M.obj ⟨⟨x.1⟩⟩
  map α := Discrete.natTrans fun y => Limits.Sigma.map fun x => α.app ⟨⟨x.1⟩⟩
  map_id M := by
    ext y : 2
    exact Sigma.hom_ext _ _ fun x => by
      simp only [Discrete.functor_obj_eq_as, NatTrans.id_app, Sigma.map_id,
        Discrete.natTrans_app, Category.comp_id]
  map_comp α β := by
    ext y : 2
    exact Sigma.hom_ext _ _ fun x => by
      simp only [Discrete.functor_obj_eq_as, NatTrans.comp_app, Discrete.natTrans_app,
        Sigma.ι_map, Category.assoc, Sigma.ι_map_assoc]

/-- The identity shift (only the heart is modelled). -/
def trivialShift (X : Type) : ShiftMkCore (Sh X) ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := (Functor.leftUnitor _).symm
  assoc_hom_app _ _ _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.symm_hom, Functor.leftUnitor_inv_app,
      Functor.id_map, Category.comp_id, eqToHom_refl]
  zero_add_hom_app _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.symm_hom, Functor.leftUnitor_inv_app,
      eqToHom_refl, Iso.refl_inv, NatTrans.id_app, Functor.id_map, Category.comp_id]
  add_zero_hom_app _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.symm_hom, Functor.leftUnitor_inv_app,
      eqToHom_refl, Iso.refl_inv, NatTrans.id_app, Category.comp_id]

/-- `(𝟙_! M)_y = ⊕_{x = y} M_x ≅ M_y`. -/
def pushIdIso {X : Type} (M : Sh X) (y : X) :
    ∐ (fun x : {x : X // x = y} => M.obj ⟨⟨x.1⟩⟩) ≅ M.obj ⟨⟨y⟩⟩ where
  hom := Sigma.desc fun x => M.map (Discrete.eqToHom (ULift.ext _ _ x.2))
  inv := Sigma.ι (fun x : {x : X // x = y} => M.obj ⟨⟨x.1⟩⟩) ⟨y, rfl⟩
  hom_inv_id := by
    refine Sigma.hom_ext _ _ fun ⟨x, hx⟩ => ?_
    subst hx
    rw [Sigma.ι_desc_assoc, show Discrete.eqToHom _ = 𝟙 _ from Subsingleton.elim _ _, M.map_id,
      Category.id_comp, Category.comp_id]
  inv_hom_id := by
    rw [Sigma.ι_desc, show Discrete.eqToHom _ = 𝟙 _ from Subsingleton.elim _ _, M.map_id]

/-- Naturality of `pushIdIso`. -/
lemma pushIdIso_inv_naturality {X : Type} {M N : Sh X} (α : M ⟶ N) (y : X) :
    α.app ⟨⟨y⟩⟩ ≫ (pushIdIso N y).inv =
      (pushIdIso M y).inv ≫ ((shPush fun x : X => x).map α).app ⟨⟨y⟩⟩ := by
  simp only [pushIdIso, shPush, Discrete.natTrans_app]
  exact (Sigma.ι_map (fun x : {x : X // x = y} => α.app ⟨⟨x.1⟩⟩) ⟨y, rfl⟩).symm

/-- The sheaf formalism of sheaves of `ℚ`-vector spaces on discrete spaces. -/
def shModel : ShriekSheafFormalism.{1} (Type) where
  D X := Sh X
  hasShift X := hasShiftMk _ _ (trivialShift X)
  pull f := shPull fun x => f x
  pushShriek f := shPush fun x => f x
  pullId X := NatIso.ofComponents (fun M => Discrete.natIso fun _ => Iso.refl _)
  pullComp f g := NatIso.ofComponents (fun M => Discrete.natIso fun _ => Iso.refl _)
  pushShriekId X := (NatIso.ofComponents
    (fun M => Discrete.natIso fun y => (pushIdIso M y.as.down).symm)
    (fun α => by
      ext y : 2
      exact pushIdIso_inv_naturality α y.as.down)).symm

/-- The Frobenius of `Z = U = {0, 1}`, swapping the two points. -/
def swapFrob : (Fin 2 : Type) ⟶ Fin 2 := TypeCat.ofHom (Equiv.swap 0 1)

/-- `Frob ∘ 𝟙 = 𝟙 ∘ Frob`. -/
lemma swapFrob_comm : swapFrob ≫ 𝟙 _ = 𝟙 _ ≫ swapFrob := by
  rw [Category.comp_id, Category.id_comp]

/-- `S|_U ≅ ℚ` for the constant sheaf `S = ℚ` on `U = Z`. -/
def constRestrict :
    (shModel.pull (𝟙 (Fin 2 : Type))).obj (𝟙_ (shModel.D (Fin 2))) ≅ 𝟙_ (shModel.D (Fin 2)) :=
  Discrete.natIso fun _ => Iso.refl _

/-- Components of a composite in `shModel`. -/
lemma shModel_comp_app {X : Type} {A B D : shModel.D X} (f : A ⟶ B) (g : B ⟶ D)
    (x : Discrete (ULift.{1} X)) :
    NatTrans.app (f ≫ g) x = NatTrans.app f x ≫ NatTrans.app g x := rfl

/-- Components of `eqToHom` in `shModel`. -/
lemma shModel_eqToHom_app {X : Type} {A B : shModel.D X} (h : A = B)
    (x : Discrete (ULift.{1} X)) :
    NatTrans.app (eqToHom h) x = eqToHom (Functor.congr_obj h x) := by
  subst h
  rfl

/-- `F₁` on the swap model: the identity of every stalk of the constant sheaf.
Catalogue: nt-not-frobenius-comparison-isomorphism-f1-for-the-satake-sheaf-on. -/
def frobeniusComparisonSwap :
    shModel.FrobeniusComparison (𝟙 _) swapFrob swapFrob swapFrob_comm constRestrict where
  iso := Discrete.natIso fun _ => Iso.refl _
  restrict := by
    refine NatTrans.ext (funext fun x => ?_)
    simp only [shModel_comp_app, shModel_eqToHom_app]
    ext
    rfl

/-- On the swap model every `F₁` is the identity `ℚ → ℚ` on each stalk.
Catalogue: nt-not-frobenius-comparison-isomorphism-f1-for-the-satake-sheaf-on. -/
theorem frobeniusComparisonSwap_app
    (φ : shModel.FrobeniusComparison (𝟙 _) swapFrob swapFrob swapFrob_comm constRestrict)
    (x : Discrete (ULift.{1} (Fin 2))) : φ.iso.hom.app x = 𝟙 _ := by
  have h := NatTrans.congr_app φ.restrict x
  simp only [shModel_comp_app, shModel_eqToHom_app] at h
  refine h.trans ?_
  ext
  rfl

/-- On the swap model every `F₁` acts on global sections `s : Z → ℚ` as the swap
`s ↦ s ∘ Frob` (composed with `Frob^*`), a non-identity map.
Catalogue: nt-not-frobenius-comparison-isomorphism-f1-for-the-satake-sheaf-on. -/
theorem frobeniusComparisonSwap_sections
    (φ : shModel.FrobeniusComparison (𝟙 _) swapFrob swapFrob swapFrob_comm constRestrict)
    (s : Fin 2 → ℚ) :
    (fun x : Fin 2 => (φ.iso.hom.app ⟨⟨x⟩⟩).hom (s (Equiv.swap 0 1 x))) = s ∘ Equiv.swap 0 1 := by
  funext x
  rw [frobeniusComparisonSwap_app]
  rfl

end FusionSanity

