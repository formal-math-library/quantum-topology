import Canon.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld
import Canon.RepresentationTheory.GeometricLanglands.Satake
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive

universe w v₁ u₁ u

noncomputable section

open CategoryTheory MonoidalCategory

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C]

/-- The modified commutativity constraint `β'_{M,N} = (𝟙 − 2 e_M ⊗ e_N) ≫ β_{M,N}` for a parity
projection `e` (`e ≫ e = e`, `e_M` the projection onto the part of `M` on the odd components of
`Gr_G`): the constraint `β` from fusion, with an extra sign `−1` when both factors are odd.
See more: lafforgue-v-chtoucas, Remarque 1.19.
Catalogue: nt-def-modified-commutativity-constraint-for-geometric-satake. -/
def modifiedBraiding (e : 𝟭 C ⟶ 𝟭 C) (he : e ≫ e = e) (X Y : C) : X ⊗ Y ≅ Y ⊗ X where
  hom := (𝟙 _ - 2 • (e.app X ⊗ₘ e.app Y)) ≫ (β_ X Y).hom
  inv := (β_ X Y).inv ≫ (𝟙 _ - 2 • (e.app X ⊗ₘ e.app Y))
  hom_inv_id := by
    have h (Z : C) : e.app Z ≫ e.app Z = e.app Z :=
      (NatTrans.comp_app e e Z).symm.trans (congr_app he Z)
    have hf : (e.app X ⊗ₘ e.app Y) ≫ (e.app X ⊗ₘ e.app Y) = e.app X ⊗ₘ e.app Y := by
      rw [tensorHom_comp_tensorHom, h, h]
    have hi : (𝟙 (X ⊗ Y) - 2 • (e.app X ⊗ₘ e.app Y)) ≫
        (𝟙 _ - 2 • (e.app X ⊗ₘ e.app Y)) = 𝟙 _ := by
      simp only [Functor.id_obj, Preadditive.sub_comp, Preadditive.comp_sub,
        Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id, hf]
      abel
    simp only [Category.assoc, Iso.hom_inv_id_assoc, hi]
  inv_hom_id := by
    have h (Z : C) : e.app Z ≫ e.app Z = e.app Z :=
      (NatTrans.comp_app e e Z).symm.trans (congr_app he Z)
    have hf : (e.app X ⊗ₘ e.app Y) ≫ (e.app X ⊗ₘ e.app Y) = e.app X ⊗ₘ e.app Y := by
      rw [tensorHom_comp_tensorHom, h, h]
    have hi : (𝟙 (X ⊗ Y) - 2 • (e.app X ⊗ₘ e.app Y)) ≫
        (𝟙 _ - 2 • (e.app X ⊗ₘ e.app Y)) = 𝟙 _ := by
      simp only [Functor.id_obj, Preadditive.sub_comp, Preadditive.comp_sub,
        Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id, hf]
      abel
    simp only [Category.assoc, reassoc_of% hi, Iso.inv_hom_id]

end CategoryTheory

namespace AlgebraicGeometry.BeilinsonDrinfeld

open HopfAlgebra
open scoped BeilinsonDrinfeld

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y) (b : G.rootDatum.Base)
  {C I : Type u} [Fintype I] (N : Set C) {n : ℕ} (p : I → Fin n) (α : I → Option ↥Nᶜ)

/-- `X(α(i))`: `X ∖ N̂` for a variable leg (`α(i) = ⋆`), the place `{v}` for a leg fixed at `v`.
See more: lafforgue-v-chtoucas, §12.3.1, unnumbered, p. 158, formulas (12.9)-(12.10).
Catalogue: nt-con-twisted-satake-sheaves-with-some-legs-fixed-at-unramified-pl. -/
def legSpace : Option ↥Nᶜ → Set C
  | none => Nᶜ
  | some v => {v.1}

/-- `Gr_I^{(I₁,…,I_n),α} = Gr_I^{(I₁,…,I_n)} ×_{X^I} ∏ᵢ X(α(i))` on `k`-points: legs `x` with
`xᵢ ∈ X(α(i))` and chains in the fibre at `x`.
See more: lafforgue-v-chtoucas, §12.3.1, unnumbered, p. 158, formulas (12.9)-(12.10).
Catalogue: nt-con-twisted-satake-sheaves-with-some-legs-fixed-at-unramified-pl. -/
def legLocus : Set (Σ x : I → C, Chains k H x n) :=
  {z | (∀ i, z.1 i ∈ legSpace N (α i)) ∧ z.2 ∈ fibre k H z.1 p}

/-- The inclusion `i : Gr_I^{(I₁,…,I_n),α} ↪ Gr_I^{(I₁,…,I_n)}|_{(X ∖ N̂)^I}` into the locus with
every leg variable, `(x, c) ↦ (x, c)`: a fixed leg sits at a place outside the level, so
`X(α(i)) ⊆ X(⋆) = X ∖ N̂`.
See more: lafforgue-v-chtoucas, §12.3.1, unnumbered, p. 158, formulas (12.9)-(12.10).
Catalogue: nt-con-twisted-satake-sheaves-with-some-legs-fixed-at-unramified-pl. -/
def legLocusInclusion : legLocus k H N p α → legLocus k H N p fun _ => none :=
  fun z => ⟨z.1, by
    have h : ∀ i x, x ∈ legSpace N (α i) → x ∈ legSpace N none := fun i => by
      rcases α i with _ | ⟨v, hv⟩
      · simp_all only [legSpace, Set.mem_compl_iff, not_false_eq_true, implies_true]
      · simp_all only [legSpace, Set.mem_singleton_iff, implies_true]
    have hz := z.2
    simp only [legLocus, Set.mem_ofPred_eq] at hz ⊢
    aesop⟩

/-- `G(O)` acting at every point of the curve, `(g, (x, c)) ↦ (x, (g(y) · c_y)_y)`, on
`Gr_I^{(I₁,…,I_n),α}`; at `x` it factors through `G_{Σ∞xᵢ}`.
See more: lafforgue-v-chtoucas, §12.3.1, unnumbered, p. 158, formulas (12.9)-(12.10).
Catalogue: nt-con-twisted-satake-sheaves-with-some-legs-fixed-at-unramified-pl. -/
def legAction : (C → ArcGroup k H k) ⊗ legLocus k H N p α ⟶ legLocus k H N p α :=
  TypeCat.ofHom fun q => ⟨⟨q.2.1.1, fun y j => q.1 y.1 • q.2.1.2 y j⟩, q.2.2.1, fun y =>
    ⟨show q.1 y.1 • q.2.1.2 y (Fin.last n) = _ by
      rw [(q.2.2.2 y).1]
      exact QuotientGroup.eq.mpr ⟨(q.1 y.1)⁻¹, by simp only [map_inv, smul_eq_mul, mul_one]⟩,
      fun j hj => congrArg (q.1 y.1 • ·) ((q.2.2.2 y).2 j hj)⟩⟩

variable [DecidableEq C]

/-- `Gr_{I,W}^{(I₁,…,I_n),α} ⊆ Gr_I^{(I₁,…,I_n),α}` for `W` with `Ĝ^I`-weight multiplicities `m`.
See more: lafforgue-v-chtoucas, §12.3.1, unnumbered, p. 158, formulas (12.9)-(12.10).
Catalogue: nt-con-twisted-satake-sheaves-with-some-legs-fixed-at-unramified-pl. -/
def legSchubertLocus (m : (I → Y) →₀ ℕ) : Set (legLocus k H N p α) :=
  {z | z.1.2 ∈ schubertFibreOfRep k H G b z.1.1 p m}

/-- The sheaves `S_{I,W,E}^{(I₁,…,I_n),α}`, `α` constant on the parts `I_j`: a functor on
representations `W` of `∏ᵢ ^LG_{α(i)}` (`LG none = ^LG`), `S(W)[shift]` perverse, equivariant and
supported on `Gr_{I,W}^α`, whose restriction along `ι : ∏ᵢ ^LG_{α(i)} → (^LG)^I` (`ι_v` the
embeddings `^LG_v → ^LG`) is the pullback `i^*S₀` of the untwisted sheaves `W' ↦ S_{I,W'}` along
`i : Gr_I^α ↪ Gr_I`. `weights W` are the weight multiplicities of `W` for the torus
`τ : T̂^I → ∏ᵢ ^LG_{α(i)}`, `χ λ` the character of `T̂` of the coweight `λ`.
See more: lafforgue-v-chtoucas, §12.3.1, unnumbered, p. 158, formulas (12.9)-(12.10).
Catalogue: nt-con-twisted-satake-sheaves-with-some-legs-fixed-at-unramified-pl. -/
structure TwistedSatakeSheaves (F : ShriekSheafFormalism.{w} (Type u)) (E : Type u) [Field E]
    (LG : Option ↥Nᶜ → Type u) [∀ a, Group (LG a)] (ι : ∀ v : ↥Nᶜ, LG (some v) →* LG none)
    (S₀ : FDRep E (I → LG none) ⥤ F.D (legLocus k H N p fun _ => none))
    (T : Type u) [CommGroup T] (τ : (I → T) →* ∀ i, LG (α i)) (χ : Y → T →* Eˣ)
    (weights : FDRep E (∀ i, LG (α i)) → (I → Y) →₀ ℕ)
    (perv : ObjectProperty (F.D (legLocus k H N p α))) (shift : ℤ) where
  /-- `α` is constant on each part `I_j = p⁻¹ j`. -/
  constant_on_parts : ∀ i i', p i = p i' → α i = α i'
  /-- `weights W λ = dim W_λ`, `W_λ = {w | τ(t) w = ∏ᵢ χ(λᵢ)(tᵢ) w}` the `λ`-weight space. -/
  weights_eq (W : FDRep E (∀ i, LG (α i))) (l : I → Y) : weights W l = Module.finrank E
    (⨅ t : I → T, LinearMap.ker (W.ρ (τ t) - ((∏ i, χ (l i) (t i) : Eˣ) : E) • LinearMap.id) :
      Submodule E W)
  /-- `W ↦ S_{I,W,E}^α`. -/
  functor : FDRep E (∀ i, LG (α i)) ⥤ F.D (legLocus k H N p α)
  /-- `S(Res_ι W') ≅ i^*S₀(W')` naturally in `W'`, `i : Gr_I^α ↪ Gr_I`. -/
  restriction : Action.res _ (MonoidHom.piMap fun i =>
      Option.rec (motive := fun a => LG a →* LG none) (MonoidHom.id _) ι (α i)) ⋙ functor ≅
    S₀ ⋙ F.pull (TypeCat.ofHom (legLocusInclusion k H N p α))
  /-- `S(W)[shift]` is perverse. -/
  perverse (W) : perv ((shiftFunctor _ shift).obj (functor.obj W))
  /-- `S(W)` is `G(O)`-equivariant. -/
  equivariant (W) : F.IsEquivariant (legAction k H N p α) (functor.obj W)
  /-- `S(W) ≅ j_!j^*S(W)` for `j : Gr_{I,W}^α ↪ Gr_I^α`. -/
  supported (W) : Nonempty ((F.pushShriek (TypeCat.ofHom
    (Subtype.val : legSchubertLocus k H G b N p α (weights W) → _))).obj
      ((F.pull (TypeCat.ofHom Subtype.val)).obj (functor.obj W)) ≅ functor.obj W)

end AlgebraicGeometry.BeilinsonDrinfeld

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u₁} [Category.{v₁} C] (F : ShriekSheafFormalism.{w} C) {Z U : C} (j : U ⟶ Z)
  (frob : Z ⟶ Z) (frobU : U ⟶ U)
  (hcomm : frobU ≫ j = j ≫ frob) {S : F.D Z} (r : (F.pull j).obj S ≅ 𝟙_ (F.D U))

/-- The Frobenius comparison `F₁ : Frob₁^*S ≅ S` of a sheaf `S` with `r : S|_U ≅ E` on an open
stratum `j : U ↪ Z` with `Frob₁ ∘ j = j ∘ Frob_U` (the Satake sheaf on
`Gr^{(I₁)}_{I₁,(ωᵢ)}/G^ad_{Σ nᵢxᵢ}`): an isomorphism whose restriction to `U` is
`j^*Frob₁^*S ≅ Frob_U^*j^*S ≅ Frob_U^*E ≅ E ≅ j^*S`, the canonical Weil structure of `E`.
See more: lafforgue-v-chtoucas, p. 63, prose and equation (3.5).
Catalogue: nt-not-frobenius-comparison-isomorphism-f1-for-the-satake-sheaf-on. -/
structure FrobeniusComparison where
  /-- `F₁ : Frob₁^*S ≅ S`. -/
  iso : (F.pull frob).obj S ≅ S
  /-- `j^*F₁` is the canonical Weil structure of `E` on `U`. -/
  restrict : (F.pull j).map iso.hom = (F.pullComp j frob).inv.app S ≫ eqToHom (by rw [hcomm]) ≫
    (F.pullComp frobU j).hom.app S ≫ (F.pull frobU).map r.hom ≫
      (Functor.Monoidal.εIso (F.pull frobU)).inv ≫ r.inv

end CategoryTheory.ShriekSheafFormalism
