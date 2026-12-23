import Canon.TensorCat.CoendPairing
import Canon.TensorCat.DualCoend.Sanity
import Canon.Lemmas.TensorCat.CoendHopfPairing
import Canon.Lemmas.TensorCat.CoendPairing
import Canon.Lemmas.TensorCat.DualCoendMul
import Canon.Lemmas.TensorCat.VecG.CoendHopfQuotient
import Canon.Lemmas.TensorCat.VecG.CoendModels

/-!
# Tests for the pairing of the coend and the quotient by its annihilator

* General properties: the pairing belongs to a coend in the sense of `TensorCat.IsDualCoend`
  and is unique when the morphisms `i_X ⊗ i_Y` are jointly epimorphic; the projection to the
  quotient is an epimorphism that kills every subobject that the pairing kills, and two
  quotients are isomorphic under the coend.  For a coend taken in the category itself the
  defining equation is the formula of the source, and in a symmetric category the two
  evaluations are not linked.
* The toric code, whose coend is the group algebra of `ℤ/2 × ℤ/2` with a nondegenerate pairing:
  it is its own quotient Hopf algebra, and it is none with another Hopf algebra structure on
  the coend or on the quotient.  Super vector spaces: the quotient Hopf algebra is the unit
  object, and not the coend.  The pairing and the Hopf algebra structure of the quotient are
  determined, and the pairing is a Hopf pairing in both variables.
* A coend in a rigid abelian category has a pairing, only one, and a quotient by its
  annihilator.  For a cowedge of the category itself the notion is the tangle on the legs of a
  universal cowedge, with the projection to the coimage of the transpose of the pairing.
* The pointed category of a bicharacter `b` on `G`, with the coend taken in `R`-modules: the
  pairing and the quotient exist, the pairing is unique, and
  `ω (δ_x ⊗ δ_y) = b(-x, y) b(y, -x)`.
* For `b(x, y) = 2 ^ (x y)` on `ℤ/3` over `ℤ/7` the values are `ω (δ_1 ⊗ δ_1) = 2` and
  `ω (δ_1 ⊗ δ_2) = 4`; the pairing is nondegenerate, so that the quotient is the coend itself,
  and the sum of the coefficients is not the projection to the quotient.
* For the trivial bicharacter on `ℤ/2` over `ℤ/7` all values are `1`, the annihilator is the
  kernel of the sum of the coefficients, and the quotient is the unit object, with that sum as
  projection; the identity is not the projection to the quotient.
* A module that is not the coend has no pairing and no quotient.
* The representations of a finite-dimensional Hopf algebra with a universal R-matrix: the
  coend `A*` has a pairing, and only one.
-/

namespace TensorCat

namespace CoendPairingSanity

open CategoryTheory MonoidalCategory Limits Pointed

universe v₁ v₂ u₁ u₂ u

/-! ### General properties -/

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D]
  {ι : C ⥤ D} [ι.Monoidal] {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}
  {ω : F ⊗ F ⟶ 𝟙_ D} {f : D} {π : F ⟶ f}

/-- Link. The object that carries the pairing is the coend `∫ X ⊗ X∨` in the sense of
`TensorCat.IsDualCoend`. -/
theorem isDualCoend_of_isPairingCokernel (h : IsPairingCokernel ι F i ω π) :
    IsDualCoend ι F i :=
  h.1.1

/-- Property. The pairing of the coend is unique when the morphisms `i_X ⊗ i_Y` are jointly
epimorphic, as they are for the coend `F ⊗ F` of the source. -/
theorem pairing_unique_of_isPairingCokernel {ω' : F ⊗ F ⟶ 𝟙_ D} {f' : D} {π' : F ⟶ f'}
    (h : IsPairingCokernel ι F i ω π) (h' : IsPairingCokernel ι F i ω' π')
    (hepi : ∀ a a' : F ⊗ F ⟶ 𝟙_ D,
      (∀ X Y : C, (i X ⊗ₘ i Y) ≫ a = (i X ⊗ₘ i Y) ≫ a') → a = a') : ω = ω' :=
  h.1.eq_of_tensorHom_jointly_epi h'.1 hepi

/-- Property. The projection to the quotient by the annihilator is an epimorphism. -/
theorem epi_of_isPairingCokernel (h : IsPairingCokernel ι F i ω π) : Epi π :=
  h.epi

/-- Property. The projection to the quotient by the annihilator kills every subobject that the
pairing kills in the first variable. -/
theorem comp_eq_zero_of_isPairingCokernel (h : IsPairingCokernel ι F i ω π) {K' : D}
    (j : K' ⟶ F) [Mono j] (hj : j ▷ F ≫ ω = 0) : j ≫ π = 0 :=
  h.comp_eq_zero j hj

/-- Property. The quotient by the annihilator is unique: two projections differ by an
isomorphism of their targets. -/
theorem exists_iso_of_isPairingCokernel {f' : D} {π' : F ⟶ f'}
    (h : IsPairingCokernel ι F i ω π) (h' : IsPairingCokernel ι F i ω π') :
    ∃ e : f ≅ f', π ≫ e.hom = π' :=
  h.exists_iso h'

end General

section Identity

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] [Preadditive C]

/-- Value. For a coend taken in the category itself, the defining equation of the pairing is
the formula of the source: `ω ∘ (i_X ⊗ i_Y)` is
`(ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)`, the braiding of `X∨` with `Y` first, with
the associators written out. -/
theorem tensorHom_comp_of_isPairingCokernel_id {F : C}
    {i : ∀ L : C, (𝟭 C).obj (L ⊗ (ᘁL : C)) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C} {f : C} {π : F ⟶ f}
    (h : IsPairingCokernel (𝟭 C) F i ω π) (X Y : C) :
    (i X ⊗ₘ i Y) ≫ ω =
      (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).hom ≫ X ◁ (α_ (ᘁX : C) Y (ᘁY : C)).inv ≫
        X ◁ (((β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom) ▷ (ᘁY : C)) ≫
          X ◁ (α_ (ᘁX : C) Y (ᘁY : C)).hom ≫ (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫
            (ε_ (ᘁX : C) X ⊗ₘ ε_ (ᘁY : C) Y) ≫ (λ_ (𝟙_ C)).hom := by
  have h1 := h.1.2 X Y
  change _ = 𝟙 _ ≫ coendPairingTangle X Y ≫ 𝟙 _ at h1
  rw [Category.id_comp, Category.comp_id] at h1
  exact h1

end Identity

section Symmetric

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D]
  {ι : C ⥤ D} [ι.Monoidal] {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- Property. In a symmetric category the double braiding is the identity, and the pairing of
the coend is given by the two evaluations side by side: `ω ∘ (i_X ⊗ i_Y) = ev_X ⊗ ev_Y`. -/
theorem tensorHom_comp_of_isPairingCokernel_symmetric {ω : F ⊗ F ⟶ 𝟙_ D} {f : D}
    {π : F ⟶ f} (h : IsPairingCokernel ι F i ω π) (X Y : C) :
    (i X ⊗ₘ i Y) ≫ ω =
      Functor.LaxMonoidal.μ ι (X ⊗ (ᘁX : C)) (Y ⊗ (ᘁY : C)) ≫
        ι.map ((ε_ (ᘁX : C) X ⊗ₘ ε_ (ᘁY : C) Y) ≫ (λ_ (𝟙_ C)).hom) ≫
          Functor.OplaxMonoidal.η ι := by
  rw [h.1.2 X Y]
  simp [coendPairingTangle]

end Symmetric

/-! ### Rigid abelian categories and the cowedges of the category itself -/

section Rigid

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C]

/-- Property. A coend in a rigid abelian category has a pairing and a quotient by the
annihilator of the pairing, and the pairing is the same in all of them: when `F` has a left
dual and the objects of `Ĉ` have right duals, `F ⊗ F` is the coend of `(X ⊗ X∨) ⊗ (Y ⊗ Y∨)` in
the two variables, which is the uniqueness argument of the source, the right-hand sides of
the defining equations are dinatural in `X` and in `Y`, and the annihilator is the kernel of
the transpose `F ⟶ 𝟙 ⊗ F∨` of the pairing. -/
theorem exists_isPairingCokernel_of_rigid {D : Type u₂} [Category.{v₂} D]
    [MonoidalCategory D] [Abelian D] [RightRigidCategory D] {ι : C ⥤ D} [ι.Monoidal] {F : D}
    [HasLeftDual F] {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} (h : IsDualCoend ι F i) :
    ∃ (ω : F ⊗ F ⟶ 𝟙_ D) (f : D) (π : F ⟶ f), IsPairingCokernel ι F i ω π ∧
      ∀ (ω' : F ⊗ F ⟶ 𝟙_ D) (f' : D) (π' : F ⟶ f'),
        IsPairingCokernel ι F i ω' π' → ω' = ω := by
  obtain ⟨ω, hω, huniq⟩ := h.existsUnique_isPairingOfCoend
  exact ⟨ω, _, _, hω.isPairingCokernel_coimage_π, fun ω' _ _ h' => huniq ω' h'.1⟩

/-- For a cowedge `c` of the bifunctor `(B, A) ↦ A ⊗ B∨` of `C` itself, the pairing of a
quotient datum pairs the legs of `c` by `(ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)`,
and `c` is universal, that is, the coend in Mathlib's sense. -/
theorem isColimit_of_isPairingCokernel_id [Preadditive C] (c : Cowedge (leftDualBifunctor C))
    {ω : c.pt ⊗ c.pt ⟶ 𝟙_ C} {f : C} {π : c.pt ⟶ f}
    (h : IsPairingCokernel (𝟭 C) c.pt (fun L => c.π L) ω π) :
    Nonempty (IsColimit c) ∧ ∀ X Y : C, (c.π X ⊗ₘ c.π Y) ≫ ω = coendPairingTangle X Y :=
  (isPairingOfCoend_id_iff c ω).1 h.1

/-- In a rigid abelian braided category with a universal cowedge in it, the projection of the
coend to the coimage of the transpose `F ⟶ 𝟙 ⊗ F∨` of the pairing is the projection to the
quotient by the annihilator: the kernel of the transpose is the largest subobject that the
pairing kills in the first variable. -/
theorem isPairingCokernel_coimage_π_of_isColimit [RightRigidCategory C] [Abelian C]
    (c : Cowedge (leftDualBifunctor C)) (hc : Nonempty (IsColimit c))
    {ω : c.pt ⊗ c.pt ⟶ 𝟙_ C}
    (hω : ∀ X Y : C, (c.π X ⊗ₘ c.π Y) ≫ ω = coendPairingTangle X Y) :
    IsPairingCokernel (𝟭 C) c.pt (fun L => c.π L) ω
      (Abelian.coimage.π (tensorRightHomEquiv c.pt c.pt (c.pt)ᘁ (𝟙_ C) ω)) :=
  ((isPairingOfCoend_id_iff c ω).2 ⟨hc, hω⟩).isPairingCokernel_coimage_π

end Rigid

/-! ### The pointed category of a bicharacter -/

section PointedModel

attribute [local instance] Pointed.rigidCategory Pointed.fiberMonoidal

variable {G R : Type u} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- Example. In `R`-modules the coend of the pointed category of a bicharacter on `G`, the
free module on `G`, has a pairing and a quotient by the annihilator of the pairing. -/
theorem exists_isPairingCokernel_fiber :
    ∃ (ω : ModuleCat.of R (G →₀ R) ⊗ ModuleCat.of R (G →₀ R) ⟶ 𝟙_ (ModuleCat.{u} R))
      (f : ModuleCat.{u} R) (π : ModuleCat.of R (G →₀ R) ⟶ f),
      IsPairingCokernel (fiber b) (ModuleCat.of R (G →₀ R))
        (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) ω π :=
  ⟨_, _, ModuleCat.ofHom (LinearMap.ker (pairingForm fun x y : G =>
      (b.toFun (-x) y : R) * (b.toFun y (-x) : R))).mkQ,
    (isPairingCokernel_fiber_iff _).2
      ⟨rfl, Submodule.mkQ_surjective _, Submodule.ker_mkQ _⟩⟩

/-- Value. The pairing of the coend of the pointed category of a bicharacter `b` is
`ω (δ_x ⊗ δ_y) = b(-x, y) b(y, -x)`: the double braiding of the dual of `x`, of degree `-x`,
with `y`. -/
theorem hom_single_tmul_single_of_isPairingCokernel_fiber
    {ω : ModuleCat.of R (G →₀ R) ⊗ ModuleCat.of R (G →₀ R) ⟶ 𝟙_ (ModuleCat.{u} R)}
    {f : ModuleCat.{u} R} {π : ModuleCat.of R (G →₀ R) ⟶ f}
    (h : IsPairingCokernel (fiber b) (ModuleCat.of R (G →₀ R))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) ω π) (x y : G) :
    ω.hom (Finsupp.single x (1 : R) ⊗ₜ[R] Finsupp.single y (1 : R)) =
      (b.toFun (-x) y : R) * (b.toFun y (-x) : R) := by
  rw [((isPairingCokernel_fiber_iff π).1 h).1, pairingHom_tmul, pairingForm_single_single,
    one_mul, one_mul]

/-- Property. The pairing of the coend of the pointed category is determined: two quotient
data have the same pairing. -/
theorem pairing_unique_of_isPairingCokernel_fiber
    {ω ω' : ModuleCat.of R (G →₀ R) ⊗ ModuleCat.of R (G →₀ R) ⟶ 𝟙_ (ModuleCat.{u} R)}
    {f f' : ModuleCat.{u} R} {π : ModuleCat.of R (G →₀ R) ⟶ f}
    {π' : ModuleCat.of R (G →₀ R) ⟶ f'}
    (h : IsPairingCokernel (fiber b) (ModuleCat.of R (G →₀ R))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) ω π)
    (h' : IsPairingCokernel (fiber b) (ModuleCat.of R (G →₀ R))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) ω' π') : ω = ω' :=
  ((isPairingCokernel_fiber_iff π).1 h).1.trans
    ((isPairingCokernel_fiber_iff π').1 h').1.symm

/-- Value. For the bicharacter `b(x, y) = 2 ^ (x y)` on `ℤ/3` with values in `ℤ/7`, the pairing
of the coend has `ω (δ_1 ⊗ δ_1) = b(2, 1) b(1, 2) = 2`, `ω (δ_1 ⊗ δ_2) = b(2, 2) b(2, 2) = 4` and
`ω (δ_0 ⊗ δ_1) = 1`.  Without the double braiding both values would be `1`, and with the
inverse braidings they would be `4` and `2`. -/
theorem hom_single_tmul_single_of_isPairingCokernel_bicharThree
    {ω : ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7) ⊗ ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7) ⟶
      𝟙_ (ModuleCat.{0} (ZMod 7))}
    {f : ModuleCat.{0} (ZMod 7)} {π : ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7) ⟶ f}
    (h : IsPairingCokernel (fiber bicharThree) (ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) ω π) :
    ω.hom (Finsupp.single 1 (1 : ZMod 7) ⊗ₜ[ZMod 7] Finsupp.single 1 (1 : ZMod 7)) = 2 ∧
      ω.hom (Finsupp.single 1 (1 : ZMod 7) ⊗ₜ[ZMod 7] Finsupp.single 2 (1 : ZMod 7)) = 4 ∧
      ω.hom (Finsupp.single 0 (1 : ZMod 7) ⊗ₜ[ZMod 7] Finsupp.single 1 (1 : ZMod 7)) = 1 := by
  have e : ((bicharThree.toFun (-1) 1 : (ZMod 7)ˣ) : ZMod 7) *
        (bicharThree.toFun 1 (-1) : (ZMod 7)ˣ) = 2 ∧
      ((bicharThree.toFun (-1) 2 : (ZMod 7)ˣ) : ZMod 7) *
        (bicharThree.toFun 2 (-1) : (ZMod 7)ˣ) = 4 ∧
      ((bicharThree.toFun (-0) 1 : (ZMod 7)ˣ) : ZMod 7) *
        (bicharThree.toFun 1 (-0) : (ZMod 7)ˣ) = 1 := by
    decide
  simp only [hom_single_tmul_single_of_isPairingCokernel_fiber h]
  exact e

/-- Example (nondegenerate pairing). For `b(x, y) = 2 ^ (x y)` on `ℤ/3` with values in `ℤ/7`
the pairing of the coend has annihilator zero, and the quotient by the annihilator is the
coend itself, with the identity as projection. -/
theorem isPairingCokernel_id_bicharThree :
    ∃ ω : ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7) ⊗
        ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7) ⟶ 𝟙_ (ModuleCat.{0} (ZMod 7)),
      IsPairingCokernel (fiber bicharThree) (ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7))
        (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) ω
        (𝟙 (ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7))) := by
  refine ⟨_, (isPairingCokernel_fiber_iff _).2 ⟨rfl, Function.surjective_id, ?_⟩⟩
  rw [ker_pairingForm_bicharThree]
  exact LinearMap.ker_id

/-- Non-example. For `b(x, y) = 2 ^ (x y)` on `ℤ/3` the sum of the coefficients, a surjective
morphism from the coend to the unit object, is not the projection to the quotient by the
annihilator: it kills `δ_0 - δ_1`, which the pairing does not. -/
theorem not_isPairingCokernel_sum_bicharThree
    (ω : ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7) ⊗ ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7) ⟶
      𝟙_ (ModuleCat.{0} (ZMod 7))) :
    ¬ IsPairingCokernel (fiber bicharThree) (ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) ω
      (ModuleCat.ofHom (Finsupp.linearCombination (ZMod 7) fun _ : ZMod 3 => (1 : ZMod 7))) := by
  intro h
  have hk := ((isPairingCokernel_fiber_iff _).1 h).2.2
  rw [ker_pairingForm_bicharThree] at hk
  have : Fact (1 < 3) := ⟨by decide⟩
  obtain ⟨hmem, hne⟩ := single_sub_single_mem_ker 3
  exact hne ((Submodule.eq_bot_iff _).1 hk _ hmem)

/-- Non-example. The zero morphism is not the pairing of the coend of the pointed category of
`b(x, y) = 2 ^ (x y)` on `ℤ/3`, whatever the projection. -/
theorem not_isPairingCokernel_zero_bicharThree {f : ModuleCat.{0} (ZMod 7)}
    (π : ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7) ⟶ f) :
    ¬ IsPairingCokernel (fiber bicharThree) (ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) 0 π := by
  intro h
  have h1 := (hom_single_tmul_single_of_isPairingCokernel_bicharThree h).1
  rw [ModuleCat.hom_zero, LinearMap.zero_apply] at h1
  have e : (0 : ZMod 7) ≠ 2 := by decide
  exact e h1

/-- Value. For the trivial bicharacter on `ℤ/2` with values in `ℤ/7`, a symmetric category, the
pairing of the coend has all values `ω (δ_x ⊗ δ_y) = 1`. -/
theorem hom_single_tmul_single_of_isPairingCokernel_bicharTwo
    {ω : ModuleCat.of (ZMod 7) (ZMod 2 →₀ ZMod 7) ⊗ ModuleCat.of (ZMod 7) (ZMod 2 →₀ ZMod 7) ⟶
      𝟙_ (ModuleCat.{0} (ZMod 7))}
    {f : ModuleCat.{0} (ZMod 7)} {π : ModuleCat.of (ZMod 7) (ZMod 2 →₀ ZMod 7) ⟶ f}
    (h : IsPairingCokernel (fiber bicharTwo) (ModuleCat.of (ZMod 7) (ZMod 2 →₀ ZMod 7))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) ω π) (x y : ZMod 2) :
    ω.hom (Finsupp.single x (1 : ZMod 7) ⊗ₜ[ZMod 7] Finsupp.single y (1 : ZMod 7)) = 1 := by
  rw [hom_single_tmul_single_of_isPairingCokernel_fiber h]
  simp [bicharTwo]

/-- Example (degenerate pairing). For the trivial bicharacter on `ℤ/2` with values in `ℤ/7` the
annihilator of the pairing of the coend is the kernel of the sum of the coefficients, and the
quotient by the annihilator is the unit object `ℤ/7`, with the sum of the coefficients as
projection: the quotient of the coend of a symmetric category is the unit object. -/
theorem isPairingCokernel_sum_bicharTwo :
    ∃ ω : ModuleCat.of (ZMod 7) (ZMod 2 →₀ ZMod 7) ⊗
        ModuleCat.of (ZMod 7) (ZMod 2 →₀ ZMod 7) ⟶ 𝟙_ (ModuleCat.{0} (ZMod 7)),
      IsPairingCokernel (fiber bicharTwo) (ModuleCat.of (ZMod 7) (ZMod 2 →₀ ZMod 7))
        (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) ω
        (ModuleCat.ofHom
          (Finsupp.linearCombination (ZMod 7) fun _ : ZMod 2 => (1 : ZMod 7))) := by
  refine ⟨_, (isPairingCokernel_fiber_iff _).2
    ⟨rfl, surjective_linearCombination_one, ?_⟩⟩
  have hc : (fun x y : ZMod 2 => ((bicharTwo.toFun (-x) y : (ZMod 7)ˣ) : ZMod 7) *
      (bicharTwo.toFun y (-x) : (ZMod 7)ˣ)) = fun _ _ => 1 := by
    funext x y
    simp [bicharTwo]
  rw [hc, ker_pairingForm_one]
  rfl

/-- Non-example. For the trivial bicharacter on `ℤ/2` the coend itself, with the identity as
projection, is not the quotient by the annihilator of the pairing: the pairing kills
`δ_0 - δ_1`, and the annihilator is the largest subobject that it kills. -/
theorem not_isPairingCokernel_id_bicharTwo
    (ω : ModuleCat.of (ZMod 7) (ZMod 2 →₀ ZMod 7) ⊗ ModuleCat.of (ZMod 7) (ZMod 2 →₀ ZMod 7) ⟶
      𝟙_ (ModuleCat.{0} (ZMod 7))) :
    ¬ IsPairingCokernel (fiber bicharTwo) (ModuleCat.of (ZMod 7) (ZMod 2 →₀ ZMod 7))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) ω
      (𝟙 (ModuleCat.of (ZMod 7) (ZMod 2 →₀ ZMod 7))) := by
  intro h
  have hk := ((isPairingCokernel_fiber_iff _).1 h).2.2
  have hc : (fun x y : ZMod 2 => ((bicharTwo.toFun (-x) y : (ZMod 7)ˣ) : ZMod 7) *
      (bicharTwo.toFun y (-x) : (ZMod 7)ˣ)) = fun _ _ => 1 := by
    funext x y
    simp [bicharTwo]
  rw [hc, ker_pairingForm_one] at hk
  have : Fact (1 < 2) := ⟨by decide⟩
  obtain ⟨hmem, hne⟩ := single_sub_single_mem_ker 2
  have hmem' : (Finsupp.single (0 : ZMod 2) (1 : ZMod 7) - Finsupp.single (1 : ZMod 2) 1) ∈
      LinearMap.ker (ModuleCat.Hom.hom (𝟙 (ModuleCat.of (ZMod 7) (ZMod 2 →₀ ZMod 7)))) := by
    rw [hk]
    exact hmem
  exact hne hmem'

/-- Non-example. A larger free module that receives the same morphisms is not the coend, and
so it has no pairing of the coend and no quotient, although a bilinear form with the
prescribed values on the vectors `i_X ⊗ i_Y` exists on it. -/
theorem not_isPairingCokernel_fiber_option
    (ω : ModuleCat.of (ZMod 7) (Option (ZMod 2) →₀ ZMod 7) ⊗
      ModuleCat.of (ZMod 7) (Option (ZMod 2) →₀ ZMod 7) ⟶ 𝟙_ (ModuleCat.{0} (ZMod 7)))
    {f : ModuleCat.{0} (ZMod 7)} (π : ModuleCat.of (ZMod 7) (Option (ZMod 2) →₀ ZMod 7) ⟶ f) :
    ¬ IsPairingCokernel (fiber bicharTwo)
      (ModuleCat.of (ZMod 7) (Option (ZMod 2) →₀ ZMod 7))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle (some L.deg))) ω π :=
  fun h => DualCoendSanity.not_isDualCoend_fiber_option h.1.1

end PointedModel

/-! ### The quotient Hopf algebra -/

section HopfQuotient

open scoped MonObj ComonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D]
  [BraidedCategory D] [∀ Z : D, (tensorLeft Z).IsLeftAdjoint]
  [∀ Z : D, (tensorRight Z).IsLeftAdjoint] {ι : C ⥤ D} [ι.Braided] [ι.Full] [ι.Faithful] {F : D}
  {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- Property. The pairing is the only morphism with the values of the defining equation. -/
theorem pairing_unique_of_isCoendPairingQuotient [HopfObj F] {ω : F ⊗ F ⟶ 𝟙_ D} {f : D}
    [HopfObj f] {π : F ⟶ f} (h : IsCoendPairingQuotient ι F i ω π) {ω' : F ⊗ F ⟶ 𝟙_ D}
    (h' : IsPairingOfCoend ι F i ω') : ω' = ω :=
  h'.1.tensorHom_jointly_epi _ _ fun X Y => (h'.2 X Y).trans (h.isPairingCokernel.1.2 X Y).symm

/-- Property. The product of the coend is determined on the components. -/
theorem mul_unique_of_isCoendPairingQuotient [HopfObj F] {ω : F ⊗ F ⟶ 𝟙_ D} {f : D}
    [HopfObj f] {π : F ⟶ f} (h : IsCoendPairingQuotient ι F i ω π) {m : F ⊗ F ⟶ F}
    (hm : ∀ L M : C, (i L ⊗ₘ i M) ≫ m =
      Functor.LaxMonoidal.μ ι _ _ ≫ ι.map (dualCoendBraidLM L M) ≫ i (L ⊗ M)) : m = μ[F] :=
  h.isPairingCokernel.1.1.tensorHom_jointly_epi _ _ fun L M =>
    (hm L M).trans (h.isCoendHopfAlgebra.1 L M).symm

/-- Property. The product of the quotient is the only one that the projection respects. -/
theorem quotientMul_unique_of_isCoendPairingQuotient [HopfObj F] {ω : F ⊗ F ⟶ 𝟙_ D} {f : D}
    [HopfObj f] {π : F ⟶ f} (h : IsCoendPairingQuotient ι F i ω π) {m : f ⊗ f ⟶ f}
    (hm : μ[F] ≫ π = (π ⊗ₘ π) ≫ m) : m = μ[f] :=
  h.isPairingCokernel.epi_tensorHom.left_cancellation m μ[f] (hm.symm.trans h.isMonHom.mul_hom)

/-- Property. The pairing is a Hopf pairing in the first variable: with the coproduct `z₁ ⊗ z₂` of
`z`, `ω (x y, z) = ω (y, z₁) ω (x, z₂)` and `ω (1, z) = ε (z)`. -/
theorem hopfPairing_left_of_isCoendPairingQuotient [HopfObj F] {ω : F ⊗ F ⟶ 𝟙_ D} {f : D}
    [HopfObj f] {π : F ⟶ f} (h : IsCoendPairingQuotient ι F i ω π) :
    μ[F] ▷ F ≫ ω =
        (α_ F F F).hom ≫ F ◁ (F ◁ Δ[F] ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) ≫ ω ∧
      η[F] ▷ F ≫ ω = (λ_ F).hom ≫ ε[F] :=
  ⟨h.isPairingCokernel.1.mul_whiskerRight_comp h.isCoendHopfAlgebra,
    h.isPairingCokernel.1.one_whiskerRight_comp h.isCoendHopfAlgebra⟩

/-- Property. The pairing is a Hopf pairing in the second variable: with the coproduct `x₁ ⊗ x₂` of
`x`, `ω (x, y z) = ω (x₂, y) ω (x₁, z)` and `ω (x, 1) = ε (x)`. -/
theorem hopfPairing_right_of_isCoendPairingQuotient [HopfObj F] {ω : F ⊗ F ⟶ 𝟙_ D} {f : D}
    [HopfObj f] {π : F ⟶ f} (h : IsCoendPairingQuotient ι F i ω π) :
    F ◁ μ[F] ≫ ω =
        (α_ F F F).inv ≫ (Δ[F] ▷ F ≫ (α_ F F F).hom ≫ F ◁ ω ≫ (ρ_ F).hom) ▷ F ≫ ω ∧
      F ◁ η[F] ≫ ω = (ρ_ F).hom ≫ ε[F] :=
  ⟨h.isPairingCokernel.1.whiskerLeft_mul_comp h.isCoendHopfAlgebra,
    h.isPairingCokernel.1.whiskerLeft_one_comp h.isCoendHopfAlgebra⟩

end HopfQuotient

section GradedModels

open VecG groupCohomology
open scoped MonObj ComonObj

/-- Example (toric code). The group algebra of `ℤ/2 × ℤ/2` is the Hopf algebra of the coend. -/
theorem isCoendHopfAlgebra_toric :
    letI := coendHopfObj (k := ℚ) (toricCocycle ℚ) (fun _ _ _ => rfl) 1
    IsCoendHopfAlgebra (𝟭 (VecG ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))))
      (coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))) coendι :=
  isCoendHopfAlgebra_coendHopfObj _ _

/-- Value (toric code). The product and the unit of the Hopf algebra of the coend, whatever
structure has these components: `e_g e_h = e_{gh}` and the unit is `e_0`. -/
theorem mul_one_of_isCoendHopfAlgebra_toric
    [HopfObj (coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)))]
    (h : IsCoendHopfAlgebra (𝟭 (VecG ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))))
      (coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))) coendι)
    (g g' x : Multiplicative (ZMod 2 × ZMod 2)) :
    mat μ[coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))] (g, g') x =
        (if g * g' = x then 1 else 0) ∧
      mat η[coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))] PUnit.unit x =
        if 1 = x then 1 else 0 := by
  have hμ : μ[coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))] =
      shiftMul (toricCocycle ℚ) 1 :=
    coendι_tensorHom_jointly_epi _ _ _ fun L M => (h.1 L M).trans
      (tensorHom_coendι_comp_shiftMul _ (fun _ _ _ => rfl) L M).symm
  have hη : η[coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))] =
      shiftOne (toricCocycle ℚ) 1 :=
    one_eq_shiftOne _ (fun _ _ _ => rfl) (hμ ▸ MonObj.one_mul _)
  rw [hμ, hη, shiftMul, shiftOne, mat_smap, mat_smap]
  simp

/-- Value (toric code). The counit and the coproduct of the Hopf algebra of the coend, whatever
structure has these components: `ε e_g = 1` and `Δ e_g = e_g ⊗ e_g`. -/
theorem counit_comul_of_isCoendHopfAlgebra_toric
    [HopfObj (coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)))]
    (h : IsCoendHopfAlgebra (𝟭 (VecG ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))))
      (coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))) coendι)
    (g : Multiplicative (ZMod 2 × ZMod 2)) (q : Multiplicative (ZMod 2 × ZMod 2) ×
      Multiplicative (ZMod 2 × ZMod 2)) :
    mat ε[coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))] g PUnit.unit = 1 ∧
      mat Δ[coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))] g q =
        if (g, g) = q then 1 else 0 := by
  have hε : ε[coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))] =
      sumCounit (toricCocycle ℚ) :=
    coendObj_hom_ext _ fun _ =>
      (h.2.1 _).trans (coendι_comp_sumCounit _ (fun _ _ _ => rfl) _).symm
  have hΔ : Δ[coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))] =
      diagComul (toricCocycle ℚ) :=
    coendObj_hom_ext _ fun _ =>
      (h.2.2 _).trans (coendι_comp_diagComul _ (fun _ _ _ => rfl) _).symm
  rw [hε, hΔ, sumCounit, diagComul, mat_smap, mat_smap]
  simp

/-- Non-example (toric code). The group law shifted by `(1, 0)` gives another Hopf algebra on
the coend, which is not the Hopf algebra of the coend. -/
theorem not_isCoendHopfAlgebra_shift_toric :
    letI := coendHopfObj (k := ℚ) (toricCocycle ℚ) (fun _ _ _ => rfl)
      (Multiplicative.ofAdd (1, 0))
    ¬ IsCoendHopfAlgebra (𝟭 (VecG ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))))
      (coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))) coendι := by
  let _ := coendHopfObj (k := ℚ) (toricCocycle ℚ) (fun _ _ _ => rfl)
    (Multiplicative.ofAdd (1, 0))
  intro h
  have h₀ : shiftMul (toricCocycle ℚ) (Multiplicative.ofAdd (1, 0)) =
      shiftMul (toricCocycle ℚ) 1 :=
    coendι_tensorHom_jointly_epi _ _ _ fun L M => (h.1 L M).trans
      (tensorHom_coendι_comp_shiftMul _ (fun _ _ _ => rfl) L M).symm
  exact absurd (eq_of_shiftMul_eq _ h₀) (by decide)

/-- Example (toric code). The coend of the toric code over `ℚ`, the group algebra of
`ℤ/2 × ℤ/2`, is its own quotient Hopf algebra: the pairing is nondegenerate. -/
theorem exists_isCoendPairingQuotient_toric :
    letI := coendHopfObj (k := ℚ) (toricCocycle ℚ) (fun _ _ _ => rfl) 1
    ∃ ω, IsCoendPairingQuotient (𝟭 (VecG ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))))
      (coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))) coendι ω
      (𝟙 (coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)))) :=
  ⟨_, VecG.isCoendPairingQuotient_id _ _
    (eq_zero_of_sum_mul_pairingScalar_toricCocycle two_ne_zero)⟩

/-- Value (toric code). The pairing of the coend sends the basis vectors of `(1, 0)` and
`(0, 1)` to `-1`, and those of `(1, 0)` and `(1, 0)` to `1`. -/
theorem mat_pairing_of_isCoendPairingQuotient_toric
    (ω : coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)) ⊗
      coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)) ⟶ 𝟙_ _)
    (h : letI := coendHopfObj (k := ℚ) (toricCocycle ℚ) (fun _ _ _ => rfl) 1
      IsCoendPairingQuotient (𝟭 (VecG ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))))
        (coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))) coendι ω
        (𝟙 (coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))))) :
    mat ω (Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)) PUnit.unit = -1 ∧
      mat ω (Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (1, 0)) PUnit.unit = 1 := by
  let _ := coendHopfObj (k := ℚ) (toricCocycle ℚ) (fun _ _ _ => rfl) 1
  obtain rfl := pairing_unique_of_isCoendPairingQuotient h
    (isPairingOfCoend_coendPairing (toricCocycle ℚ))
  rw [mat_coendPairing, mat_coendPairing, pairingScalar_toricCocycle, pairingScalar_toricCocycle]
  constructor <;> rfl

/-- Non-example (toric code). The coend with the group law shifted by `(1, 0)` is a Hopf
algebra, but it is not the Hopf algebra of the coend, so it has no quotient. -/
theorem not_isCoendPairingQuotient_shift_toric
    (ω : coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)) ⊗
      coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)) ⟶ 𝟙_ _) :
    letI := coendHopfObj (k := ℚ) (toricCocycle ℚ) (fun _ _ _ => rfl)
      (Multiplicative.ofAdd (1, 0))
    ¬ IsCoendPairingQuotient (𝟭 (VecG ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))))
      (coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))) coendι ω
      (𝟙 (coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)))) := fun h => by
  obtain ⟨h₁, -, -, -⟩ := h
  exact not_isCoendHopfAlgebra_shift_toric h₁

/-- Non-example (toric code). With the group law shifted on the quotient alone, the projection
is no morphism of Hopf algebras. -/
theorem not_isCoendPairingQuotient_shiftTarget_toric
    (ω : coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)) ⊗
      coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)) ⟶ 𝟙_ _) :
    ¬ @IsCoendPairingQuotient _ _ _ _ _ _ _ _ _ _ _ _
      (𝟭 (VecG ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)))) _ _ _
      (coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)))
      (coendHopfObj (toricCocycle ℚ) (fun _ _ _ => rfl) 1) coendι ω _
      (coendHopfObj (toricCocycle ℚ) (fun _ _ _ => rfl) (Multiplicative.ofAdd (1, 0)))
      (𝟙 (coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)))) := fun h => by
  obtain ⟨-, -, ⟨-, h₁⟩, -⟩ := h
  have h₀ : shiftMul (toricCocycle ℚ) 1 ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ shiftMul (toricCocycle ℚ) (Multiplicative.ofAdd (1, 0)) := h₁
  rw [Category.comp_id, id_tensorHom_id, Category.id_comp] at h₀
  exact absurd (eq_of_shiftMul_eq _ h₀) (by decide)

/-- Example (super vector spaces). The pairing has all values `1`, and the quotient Hopf algebra
of the coend is the unit object. -/
theorem exists_isCoendPairingQuotient_sVec :
    letI := coendHopfObj (k := ℚ) (sVecCocycle ℚ) (fun _ _ _ => rfl) 1
    letI := unitHopfObj (k := ℚ) (sVecCocycle ℚ) (fun _ _ _ => rfl)
    ∃ ω, IsCoendPairingQuotient (𝟭 (VecG ℚ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ))))
      (coendObj ℚ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ))) coendι ω
      (coendSum ℚ (sVecCocycle ℚ)) :=
  ⟨_, isCoendPairingQuotient_coendSum _ _ pairingScalar_sVecCocycle⟩

/-- Non-example (super vector spaces). The coend is not its own quotient Hopf algebra: the
annihilator of the pairing is not zero. -/
theorem not_isCoendPairingQuotient_id_sVec
    (ω : coendObj ℚ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ)) ⊗
      coendObj ℚ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ)) ⟶ 𝟙_ _) :
    letI := coendHopfObj (k := ℚ) (sVecCocycle ℚ) (fun _ _ _ => rfl) 1
    ¬ IsCoendPairingQuotient (𝟭 (VecG ℚ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ))))
      (coendObj ℚ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ))) coendι ω
      (𝟙 (coendObj ℚ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ)))) := by
  let _ := coendHopfObj (k := ℚ) (sVecCocycle ℚ) (fun _ _ _ => rfl) 1
  intro h
  obtain rfl := pairing_unique_of_isCoendPairingQuotient h
    (isPairingOfCoend_coendPairing (sVecCocycle ℚ))
  obtain ⟨e, he⟩ := h.isPairingCokernel.exists_iso
    (isPairingCokernel_coendSum (sVecCocycle ℚ) pairingScalar_sVecCocycle)
  rw [Category.id_comp] at he
  have heq : coendBasis ℚ (sVecCocycle ℚ) (Multiplicative.ofAdd 1) ≫ coendSum ℚ (sVecCocycle ℚ) =
      coendBasis ℚ (sVecCocycle ℚ) 1 ≫ coendSum ℚ (sVecCocycle ℚ) := by
    apply VecG.hom_ext
    intro u v
    rw [mat_coendBasis_comp, mat_coendBasis_comp, mat_coendSum, mat_coendSum]
  rw [← he, cancel_mono] at heq
  have h1 := congrArg (fun φ => mat φ PUnit.unit (Multiplicative.ofAdd (1 : ZMod 2))) heq
  have h2 : (if (Multiplicative.ofAdd (1 : ZMod 2)) = Multiplicative.ofAdd 1 then (1 : ℚ) else 0) =
      if (Multiplicative.ofAdd (1 : ZMod 2)) = 1 then 1 else 0 := h1
  rw [if_pos rfl, if_neg (by decide)] at h2
  exact one_ne_zero h2

end GradedModels

/-! ### The representations of a finite-dimensional quasitriangular Hopf algebra -/

section HopfModules

open Hopf Hopf.FDRep TensorProduct

variable {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-- The example of the source: for a finite-dimensional Hopf algebra `A` with a universal
R-matrix `R`, the coend of the category of finite-dimensional representations is the dual
space `A*` with the coadjoint action, the morphisms `i_L` being the matrix coefficients.  It
has a pairing `ω₀ : A* ⊗ A* ⟶ k`, and this is the pairing of every quotient of `A*` by the
annihilator.  The braiding is that of `R`, and the dual `L∨` is the dual space with the
action through the antipode, a left dual of `L` through the braiding.  Only the pairing is
constructed here, not the quotient. -/
theorem exists_pairing_coadjoint_fdRep {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    ∃ ω₀ : coadjoint k A ⊗ coadjoint k A ⟶ 𝟙_ (Hopf.FDRep k A),
      @IsPairingOfCoend (Hopf.FDRep k A) _ _ (braidedCategory hR)
          (@BraidedCategory.leftRigidCategoryOfRightRigidCategory (Hopf.FDRep k A) _ _
            (braidedCategory hR) _)
          (Hopf.FDRep k A) _ _ (𝟭 (Hopf.FDRep k A)) _ (coadjoint k A)
          (fun L => coendLeg L) ω₀ ∧
        ∀ (ω : coadjoint k A ⊗ coadjoint k A ⟶ 𝟙_ (Hopf.FDRep k A)) (f : Hopf.FDRep k A)
          (π : coadjoint k A ⟶ f),
          @IsPairingCokernel (Hopf.FDRep k A) _ _ (braidedCategory hR)
            (@BraidedCategory.leftRigidCategoryOfRightRigidCategory (Hopf.FDRep k A) _ _
              (braidedCategory hR) _)
            (Hopf.FDRep k A) _ _ _ (𝟭 (Hopf.FDRep k A)) _ (coadjoint k A)
            (fun L => coendLeg L) ω f π → ω = ω₀ := by
  obtain ⟨ω₀, hω₀, huniq⟩ :=
    @IsDualCoend.existsUnique_isPairingOfCoend (Hopf.FDRep k A) _ _ (braidedCategory hR)
      (@BraidedCategory.leftRigidCategoryOfRightRigidCategory (Hopf.FDRep k A) _ _
        (braidedCategory hR) _)
      (Hopf.FDRep k A) _ _ (𝟭 (Hopf.FDRep k A)) _ (coadjoint k A) (fun L => coendLeg L) _
      ((@BraidedCategory.leftRigidCategoryOfRightRigidCategory (Hopf.FDRep k A) _ _
        (braidedCategory hR) _).leftDual (coadjoint k A))
      (DualCoendSanity.isDualCoend_coadjoint_fdRep hR).1
  exact ⟨ω₀, hω₀, fun ω f π h => huniq ω h.1⟩

end HopfModules

end CoendPairingSanity

end TensorCat
