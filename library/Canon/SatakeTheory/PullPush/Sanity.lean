import Canon.Lemmas.SatakeTheory.DisjointAction.CartesianTransport
import Canon.Lemmas.SatakeTheory.DisjointAction.PullPushOf
import Canon.Lemmas.SatakeTheory.SubsetTransports
import Canon.SatakeTheory.PullPush
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Tests of pull-pushes

The subsets of the values of a functor form a family in which coCartesian edges are images and
Cartesian edges preimages.  There the pull-push of a subset is the image of its preimage, and a
canonical equivalence is the pull-push of another one exactly when its subset is the pull-push of
the subset of the other one.  For elements, taken as subsets with one element, pulling back and
pushing forward has to identify what one of the maps identifies: it works for injections, and not
for the map of two elements to one.

In every family the two canonical equivalences come, by Cartesian and by coCartesian edges, from one
transformation.  So the definition relates the equivalences themselves and not only the objects that
they compare.  Two isomorphic objects over one have a canonical equivalence of different functors
that is its own pull-push.
-/

namespace SatakeTheory.PullPushSanity

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
  SubsetOver

universe u v

section Restriction

variable {X Y S : SSet.{u}} {s t t' v w w' : S _⦋0⦌} {f : Edge s t} {d : Edge t w} {g : Edge t v}
  {x : Edge s w} {e : Edge s v} {τ : Edge.CompStruct f d x} {σ : Edge.CompStruct f g e}

/-- The two triangles of a pull-push have the side over `f` in common. -/
theorem isPullPush_iff_prisms {q : Y ⟶ S} {K : SSet.{u}} {a c : K ⊗ Δ[1] ⟶ Y} :
    IsPullPush q τ σ a c ↔ ∃ y z : K ⊗ Δ[2] ⟶ Y,
      y ≫ q = snd _ _ ≫ yonedaEquiv.symm τ.simplex ∧
      z ≫ q = snd _ _ ≫ yonedaEquiv.symm σ.simplex ∧
      K ◁ stdSimplex.δ 1 ≫ y = a ∧ K ◁ stdSimplex.δ 1 ≫ z = c ∧
      K ◁ stdSimplex.δ 2 ≫ y = K ◁ stdSimplex.δ 2 ≫ z ∧
      IsCoCartesianTransformation q g.edge (K ◁ stdSimplex.δ 0 ≫ z) ∧
      ∀ k, SSet.IsCartesianEdge q (edgeAt (K ◁ stdSimplex.δ 0 ≫ y) k) := by
  constructor
  · rintro ⟨m, h, k, ⟨y, hy, y₂, rfl, y₁⟩, ⟨z, hz, z₂, rfl, z₁⟩, hh, hg⟩
    refine ⟨y, z, hy, hz, y₁, z₁, y₂.trans z₂.symm, ⟨?_, hg⟩, fun i =>
      isCartesianEdge_of_isCoCartesianEdge_op (hh i)⟩
    rw [Category.assoc, hz, prism_face, σ.d₀]
  · rintro ⟨y, z, hy, hz, y₁, z₁, e₂, hg, hh⟩
    exact ⟨_, _, _, ⟨y, hy, rfl, rfl, y₁⟩, ⟨z, hz, e₂.symm, rfl, z₁⟩, fun i =>
      isCoCartesianEdge_op_of_isCartesianEdge (hh i), hg.2⟩

/-- A composite restricts along maps of the parameters. -/
theorem isComposite_precomp {q : Y ⟶ S} {K K' : SSet.{u}} {m h c : K ⊗ Δ[1] ⟶ Y}
    (H : IsComposite q σ m h c) (l : K' ⟶ K) :
    IsComposite q σ (l ▷ Δ[1] ≫ m) (l ▷ Δ[1] ≫ h) (l ▷ Δ[1] ≫ c) := by
  obtain ⟨z, hz, rfl, rfl, rfl⟩ := H
  exact ⟨l ▷ Δ[2] ≫ z, by rw [Category.assoc, hz, whiskerRight_snd_assoc],
    whisker_exchange_assoc _ _ _, whisker_exchange_assoc _ _ _, whisker_exchange_assoc _ _ _⟩

/-- Pull-pushes restrict along maps of the parameters. -/
theorem isPullPush_precomp {q : Y ⟶ S} {K K' : SSet.{u}} {a c : K ⊗ Δ[1] ⟶ Y}
    (H : IsPullPush q τ σ a c) (l : K' ⟶ K) :
    IsPullPush q τ σ (l ▷ Δ[1] ≫ a) (l ▷ Δ[1] ≫ c) := by
  obtain ⟨m, h, k, ha, hc, hh, hk⟩ := H
  refine ⟨_, _, _, isComposite_precomp ha l, isComposite_precomp hc l, fun i => ?_, fun i => ?_⟩ <;>
    rw [lift_whiskerRight_assoc, const_comp]
  exacts [hh _, hk _]

/-- **A single arrow**: an arrow followed by a Cartesian one is pulled back and pushed forward to
the same arrow followed by a coCartesian one. -/
theorem isPullPush_const {q : Y ⟶ S} {y z : Y _⦋2⦌} (hy : q.app _ y = τ.simplex)
    (hz : q.app _ z = σ.simplex) (h₂ : Y.δ 2 y = Y.δ 2 z) (hh : SSet.IsCartesianEdge q (Y.δ 0 y))
    (hg : IsCoCartesianEdge q (Y.δ 0 z)) (K : SSet.{u}) :
    IsPullPush q τ σ (constSimplex K (Y.δ 1 y)) (constSimplex K (Y.δ 1 z)) :=
  ⟨_, _, _, ⟨constSimplex K y, (constSimplex_comp K y q).trans (congrArg (constSimplex K ·) hy),
      prism_face y 2, prism_face y 0, prism_face y 1⟩,
    ⟨constSimplex K z, (constSimplex_comp K z q).trans (congrArg (constSimplex K ·) hz),
      (prism_face z 2).trans (congrArg (constSimplex K ·) h₂.symm), prism_face z 0, prism_face z 1⟩,
    fun i => isCoCartesianEdge_op_of_isCartesianEdge
      (cast (congrArg _ (edgeAt_constSimplex _ i).symm) hh),
    fun i => cast (congrArg _ (edgeAt_constSimplex _ i).symm) hg⟩

variable {p : X ⟶ S} {f' : Edge s t'} {g' : Edge t' v} {b : Edge s w'} {i : Edge w' w}
  {σ' : Edge.CompStruct f' g' e} {τ' : Edge.CompStruct b i x}

/-- Edges over `l` with the property `P` lead from `μ` to `ν`. -/
def Lead (q : Y ⟶ S) (l : S _⦋1⦌) (P : Y _⦋1⦌ → Prop) {K : SSet.{u}} (μ ν : K ⟶ Y) : Prop :=
  ∃ m : K ⊗ Δ[1] ⟶ Y, m ≫ q = snd _ _ ≫ yonedaEquiv.symm l ∧ ι₀ ≫ m = μ ∧ ι₁ ≫ m = ν ∧
    ∀ k, P (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ m))

/-- Each of the two transports that `E` compares is the pull-push of the one that `D` compares. -/
theorem isPullPush_transports {E : CanonicalEquivalence p σ σ'} {D : CanonicalEquivalence p τ τ'}
    {R : Under (Over.mk p)} (H : E.IsPullPushOf D R) :
    IsPullPush R.right.hom τ σ (D.transport ≫ R.hom.left) (E.transport ≫ R.hom.left) ∧
      IsPullPush R.right.hom τ σ (D.transport' ≫ R.hom.left) (E.transport' ≫ R.hom.left) := by
  obtain ⟨a, c, ⟨a₀, a₁, -⟩, ⟨c₀, c₁, -⟩, h⟩ := H
  refine ⟨?_, ?_⟩
  · rw [← a₀, ← c₀, Category.assoc, Category.assoc]
    exact isPullPush_precomp h ι₀
  · rw [← a₁, ← c₁, Category.assoc, Category.assoc]
    exact isPullPush_precomp h ι₁

/-- **The equivalence is the pull-push**: there is a transformation over `f` with constant start,
from whose end Cartesian edges over `d` lead to `D` and coCartesian edges over `g` to `E`. -/
theorem exists_transformation {q : Y ⟶ S} {r : Over.mk p ⟶ Over.mk q}
    {E : CanonicalEquivalence p σ σ'} {D : CanonicalEquivalence p τ τ'}
    (H : E.IsPullPushOf D (Under.mk r)) :
    ∃ μ : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ Y,
      Lead q f.edge (fun _ => True) ((fst _ _ ≫ (fibre p s).ι) ≫ r.left) μ ∧
      Lead q d.edge (SSet.IsCartesianEdge q) μ ((D.hom ≫ (fibre p w).ι) ≫ r.left) ∧
      Lead q g.edge (IsCoCartesianEdge q) μ ((E.hom ≫ (fibre p v).ι) ≫ r.left) := by
  obtain ⟨a, c, ⟨-, -, ha₀, ha⟩, ⟨-, -, -, hc⟩, H⟩ := H
  obtain ⟨y, z, hy, -, ya, zc, e₂, hg, hh⟩ := isPullPush_iff_prisms.1 H
  have corners : ∀ {K : SSet.{u}} (h : K ⊗ Δ[2] ⟶ Y),
      ι₀ ≫ K ◁ stdSimplex.δ 0 ≫ h = ι₁ ≫ K ◁ stdSimplex.δ 2 ≫ h ∧
      ι₁ ≫ K ◁ stdSimplex.δ 0 ≫ h = ι₁ ≫ K ◁ stdSimplex.δ 1 ≫ h ∧
      ι₀ ≫ K ◁ stdSimplex.δ 2 ≫ h = ι₀ ≫ K ◁ stdSimplex.δ 1 ≫ h := fun h => by
    simp only [← Category.assoc]
    refine ⟨?_, ?_, ?_⟩ <;>
    · refine congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
      simp only [Category.assoc, whiskerLeft_snd, ι₀_snd_assoc, ι₁_snd_assoc, const_comp]
      exact congrArg const (SSet.stdSimplex.ext _ _ fun _ => rfl)
  have comp : ∀ {K : SSet.{u}} {k l : K ⟶ X} {m : K ⟶ Y}, m = k ≫ r.left → k = l → m = l ≫ r.left :=
    fun h h' => h' ▸ h
  have base : ∀ {i : Fin 3} {l : S _⦋1⦌}, S.δ i τ.simplex = l →
      (_ ◁ stdSimplex.δ i ≫ y) ≫ q = snd _ _ ≫ yonedaEquiv.symm l := fun {i l} h =>
    (Category.assoc _ _ _).trans ((congrArg _ hy).trans ((prism_face _ i).trans
      (congrArg (snd _ _ ≫ yonedaEquiv.symm ·) h)))
  refine ⟨_, ⟨_, base τ.d₂, (corners y).2.2.trans (comp ((congrArg (ι₀ ≫ ·) ya).trans
      (Category.assoc _ _ _).symm) ha₀), rfl, fun _ => trivial⟩,
    ⟨_, base τ.d₀, (corners y).1, (corners y).2.1.trans (comp ((congrArg (ι₁ ≫ ·) ya).trans
      (Category.assoc _ _ _).symm) ha), hh⟩,
    ⟨_, hg.1, (corners z).1.trans (congrArg (ι₁ ≫ ·) e₂).symm, (corners z).2.1.trans
      (comp ((congrArg (ι₁ ≫ ·) zc).trans (Category.assoc _ _ _).symm) hc), hg.2⟩⟩

/-- **Pulling back undoes an equivalence**: where transport along `d` is one, each canonical
equivalence that starts with `f` is the pull-push of each one that goes on along `d`. -/
theorem isPullPushOf_of_isEquivalence [Quasicategory S] (hp : IsCoCartesianFibration p)
    {T : (fibre p t : SSet.{u}) ⟶ fibre p w} (hT : IsAssociatedFunctor p d T) (h : IsEquivalence T)
    (E : CanonicalEquivalence p σ σ') (D : CanonicalEquivalence p τ τ') :
    E.IsPullPushOf D (Under.mk (𝟙 (Over.mk p))) :=
  have := hp.1
  have : InnerFibration (Under.mk (𝟙 (Over.mk p))).right.hom := this
  E.isPullPushOf (fun _ he => he) (fun z hz ⟨_, h₂, e₂⟩ ⟨_, h₁, e₁⟩ =>
    isCartesianEdge_of_isEquivalence hp hT h
      (IsCoCartesianEdge.second_of_triangle hp.1 z (cast (congrArg (IsCoCartesianEdge p) e₂) h₂)
        (cast (congrArg (IsCoCartesianEdge p) e₁) h₁))
      ((δ_naturality_apply p 0 z).trans ((congrArg (S.δ 0) hz).trans τ.d₀))) D

end Restriction

section Subsets

variable {B : Type u} [Category.{v} B] {F : B ⥤ Type u} {a b c d : B} {f : a ⟶ b} {h : b ⟶ c}
  {g : b ⟶ d} {x : Edge (X := nerve B) (nerveEquiv.symm a) (nerveEquiv.symm c)}
  {e : Edge (X := nerve B) (nerveEquiv.symm a) (nerveEquiv.symm d)}
  {τ : Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk h) x}
  {σ : Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) e}

/-- **Pull-push of subsets**: an inclusion into `W` has one into the image of the preimage of `W` as
its pull-push, and no other one. -/
theorem isPullPush_subsets_iff {A : Set (F.obj a)} {W : Set (F.obj c)} {V : Set (F.obj d)}
    (hW : ∀ y ∈ A, F.map (f ≫ h) y ∈ W) (hV : ∀ y ∈ A, F.map (f ≫ g) y ∈ V) :
    IsPullPush (nerveMap (forget F)) τ σ
        (constSimplex Δ[0] (X := nerve (SubsetOver F))
          (ComposableArrows.mk₁ (⟨f ≫ h, hW⟩ : (⟨a, A⟩ : SubsetOver F) ⟶ ⟨c, W⟩)))
        (constSimplex Δ[0] (X := nerve (SubsetOver F))
          (ComposableArrows.mk₁ (⟨f ≫ g, hV⟩ : (⟨a, A⟩ : SubsetOver F) ⟶ ⟨d, V⟩))) ↔
      V = F.map g '' (F.map h ⁻¹' W) := by
  constructor
  · intro H
    obtain ⟨y, z, hy, hz, y₁, z₁, e₂, hg, hh⟩ := isPullPush_iff_prisms.1 H
    have ends {X Z : SubsetOver F} (u : X ⟶ Z) (k : (Δ[0] : SSet.{max u v}) _⦋0⦌) :
        (ι₁ ≫ constSimplex Δ[0] (X := nerve (SubsetOver F)) (ComposableArrows.mk₁ u)).app _ k =
          nerveEquiv.symm Z :=
      (δ_zero_component _ k).symm.trans ((congrArg ((nerve (SubsetOver F)).δ 0)
        (edgeAt_constSimplex _ k)).trans (ComposableArrows.ext₀ rfl))
    exact eq_image_preimage_of_prisms hy hz e₂ hg hh (stdSimplex.obj₀Equiv.symm 0)
      ((congrArg (fun r => (ι₁ ≫ r).app _ _) y₁).trans (ends _ _))
      ((congrArg (fun r => (ι₁ ≫ r).app _ _) z₁).trans (ends _ _))
  · rintro rfl
    let i : (⟨a, A⟩ : SubsetOver F) ⟶ ⟨b, F.map h ⁻¹' W⟩ := ⟨f, fun y hy => by
      simpa using hW y hy⟩
    let j : (⟨b, F.map h ⁻¹' W⟩ : SubsetOver F) ⟶ ⟨c, W⟩ := ⟨h, fun _ hy => hy⟩
    let l : (⟨b, F.map h ⁻¹' W⟩ : SubsetOver F) ⟶ ⟨d, F.map g '' (F.map h ⁻¹' W)⟩ :=
      ⟨g, fun y hy => ⟨y, hy, rfl⟩⟩
    have over {X Y Z : SubsetOver F} (i : X ⟶ Y) (j : Y ⟶ Z)
        {x : Edge (X := nerve B) (nerveEquiv.symm X.base) (nerveEquiv.symm Z.base)}
        (τ : Edge.CompStruct (nerve.edgeMk i.1) (nerve.edgeMk j.1) x) :
        (nerveMap (forget F)).app (op ⦋2⦌) (ComposableArrows.mk₂ i j) = τ.simplex :=
      nerve_ext_two
        ((δ_naturality_apply (nerveMap (forget F)) 2 _).symm.trans ((congrArg _
          (nerve.δ₂_mk₂_eq i j)).trans ((nerveMap_app_mk₁ (forget F) i).trans τ.d₂.symm)))
        ((δ_naturality_apply (nerveMap (forget F)) 0 _).symm.trans ((congrArg _
          (nerve.δ₀_mk₂_eq i j)).trans ((nerveMap_app_mk₁ (forget F) j).trans τ.d₀.symm)))
    have := isPullPush_const (over i j τ) (over i l σ)
      ((nerve.δ₂_mk₂_eq _ _).trans (nerve.δ₂_mk₂_eq _ _).symm)
      ((nerve.δ₀_mk₂_eq i j).symm ▸ (isCartesianEdge_iff j).2 rfl)
      ((nerve.δ₀_mk₂_eq i l).symm ▸ (isCoCartesianEdge_iff l).2 rfl) Δ[0]
    rwa [nerve.δ₁_mk₂_eq, nerve.δ₁_mk₂_eq] at this

variable {t w : (nerve B) _⦋0⦌} {f' : Edge (nerveEquiv.symm a) t} {g' : Edge t (nerveEquiv.symm d)}
  {i : Edge (nerveEquiv.symm a) w} {h' : Edge w (nerveEquiv.symm c)}
  {σ' : Edge.CompStruct f' g' e} {τ' : Edge.CompStruct i h' x}

/-- **Pull, then push**: for the subsets that a subfunctor `S` consists of, a canonical equivalence
is the pull-push of another one exactly when `S` at `d` is the image of the preimage of `S` at
`c`. -/
theorem isPullPushOf_subsets_iff (S : Subfunctor F) (E : CanonicalEquivalence (𝟙 (nerve B)) σ σ')
    (D : CanonicalEquivalence (𝟙 (nerve B)) τ τ') :
    E.IsPullPushOf D (subsets S) ↔ S.obj d = F.map g '' (F.map h ⁻¹' S.obj c) := by
  have fib (b : B) {K : SSet.{max u v}} (θ : K ⟶ fibre (𝟙 (nerve B)) (nerveEquiv.symm b)) :
      θ ≫ (fibre (𝟙 (nerve B)) (nerveEquiv.symm b)).ι = SSet.const (nerveEquiv.symm b) :=
    (congrArg (θ ≫ ·) ((Category.comp_id _).symm.trans (fibre_ι_comp _ _))).trans
      (SSet.comp_const _ _)
  have val {K : SSet.{max u v}} {b : B} {θ : K ⟶ nerve B} {ρ : K ⟶ nerve (SubsetOver F)}
      (hρ : ρ = θ ≫ nerveMap (ofSubfunctor S)) (hθ : θ = SSet.const (nerveEquiv.symm b))
      (k : K _⦋0⦌) : ρ.app _ k = nerveEquiv.symm (⟨b, S.obj b⟩ : SubsetOver F) := by
    subst hρ hθ
    exact ComposableArrows.ext₀ rfl
  refine ⟨fun ⟨α, γ, ⟨_, _, _, α₁⟩, ⟨_, _, _, γ₁⟩, H⟩ => ?_, fun hg => ?_⟩
  · obtain ⟨y, z, hy, hz, y₁, z₁, e₂, hg, hh⟩ := isPullPush_iff_prisms.1 H
    exact eq_image_preimage_of_prisms hy hz e₂ hg hh
      (⟨nerveEquiv.symm a, (vertex_mem_fibre_iff _ _ _).2 rfl⟩, stdSimplex.obj₀Equiv.symm 0)
      (val ((congrArg (ι₁ ≫ ·) y₁).trans (Category.assoc _ _ _).symm) (α₁.trans (fib c _)) _)
      (val ((congrArg (ι₁ ≫ ·) z₁).trans (Category.assoc _ _ _).symm) (γ₁.trans (fib d _)) _)
  · have i : S.obj a ⊆ F.map f ⁻¹' (F.map h ⁻¹' S.obj c) := fun z hz => by
      simpa using S.map (f ≫ h) hz
    obtain ⟨y, y₀, y₁, y₂, -, hh⟩ := exists_prism τ _ S i subset_rfl
    obtain ⟨z, z₀, z₁, z₂, hg', -⟩ := exists_prism σ _ S i (Set.image_subset_iff.1 hg.superset)
    exact ⟨_, _, constant_comparison_id D, constant_comparison_id E, isPullPush_iff_prisms.2
      ⟨y, z, y₀, z₀, y₁, z₁, y₂.trans z₂.symm, hg' hg, hh rfl⟩⟩

/-- Elements as subsets: where `h` identifies no other element with one that `f` reaches, a
canonical equivalence is the pull-push of another one. -/
theorem isPullPushOf_singletons (E : CanonicalEquivalence (nerveMap (CategoryOfElements.π F)) σ σ')
    (D : CanonicalEquivalence (nerveMap (CategoryOfElements.π F)) τ τ')
    (H : ∀ y : F.obj a, F.map h ⁻¹' {F.map h (F.map f y)} = {F.map f y}) :
    E.IsPullPushOf D (singletons F) := by
  obtain ⟨y, z, hy, hz, y₁, z₁, e₂, hg, hh⟩ := exists_prisms D.isComposite E.isComposite
  have key : IsPullPush (nerveMap (forget F)) τ σ (D.transport ≫ nerveMap (singleton F))
      (E.transport ≫ nerveMap (singleton F)) :=
    isPullPush_iff_prisms.2 ⟨y, z, hy, hz, y₁, z₁, e₂, hg, hh H⟩
  refine ⟨_, _, constant_comparison D, constant_comparison E, ?_⟩
  rw [Category.assoc, Category.assoc]
  exact isPullPush_precomp key (fst _ _)

/-- Elements as subsets: if a canonical equivalence is the pull-push of another one, `g` identifies
what `h` identifies with an element that `f` reaches. -/
theorem eq_of_isPullPushOf_singletons
    {E : CanonicalEquivalence (nerveMap (CategoryOfElements.π F)) σ σ'}
    {D : CanonicalEquivalence (nerveMap (CategoryOfElements.π F)) τ τ'}
    (H : E.IsPullPushOf D (singletons F)) {y : F.obj a} {z : F.obj b}
    (hz : F.map h z = F.map h (F.map f y)) : F.map g z = F.map g (F.map f y) := by
  obtain ⟨ρ, ξ, hρ, hξ, ρ₁, ξ₁, e₂, hg, hh⟩ :=
    isPullPush_iff_prisms.1 (isPullPush_transports H).1
  have := eq_image_preimage_of_prisms hρ hξ e₂ hg hh _ (ρ₁ ▸ (ends_singleton D.isComposite y).2)
    (ξ₁ ▸ (ends_singleton E.isComposite y).2)
  exact this.superset ⟨z, hz, rfl⟩

end Subsets

section Maps

/-- A map of sets as an edge. -/
abbrev mapEdge {α β : Type} (f : α → β) :
    Edge (X := nerve Type) (nerveEquiv.symm α) (nerveEquiv.symm β) :=
  nerve.edgeMk (↾f)

/-- **Example**: along an injection pulling back undoes pushing, so there are canonical
equivalences of which the one is the pull-push of the other. -/
theorem exists_isPullPushOf {α β γ δ : Type} (f : α → β) (h : β → γ) (g : β → δ)
    (hh : Function.Injective h) :
    ∃ (x e : Edge _ _) (τ τ' : Edge.CompStruct (mapEdge f) (mapEdge h) x)
      (σ σ' : Edge.CompStruct (mapEdge f) (mapEdge g) e)
      (E : CanonicalEquivalence (nerveMap (CategoryOfElements.π uliftFunctor.{1})) σ σ')
      (D : CanonicalEquivalence (nerveMap (CategoryOfElements.π uliftFunctor.{1})) τ τ'),
      E.IsPullPushOf D (singletons uliftFunctor.{1}) := by
  obtain ⟨e, σ, σ', x, τ, τ', E, D, -⟩ := LanglandsTheory.exists_canonicalEquivalence_pair
    (isCoCartesianFibration_nerveMap_π uliftFunctor.{1, 0}) (f := ↾f) (g := ↾g) rfl (g₂ := ↾h) rfl
  exact ⟨x, e, τ, τ', σ, σ', E, D, isPullPushOf_singletons E D fun y => Set.ext fun z =>
    ⟨fun hz => ULift.ext _ _ (hh (congrArg ULift.down hz)), fun hz => congrArg _ hz⟩⟩

/-- **Non-example**: two elements with one image cannot be told apart from it, so after the map of
two elements to one no canonical equivalence pulls back and pushes forward to the two elements. -/
theorem not_isPullPushOf_collapse {x e : Edge _ _}
    {τ τ' : Edge.CompStruct (mapEdge (id : Bool → Bool)) (mapEdge fun _ : Bool => ()) x}
    {σ σ' : Edge.CompStruct (mapEdge (id : Bool → Bool)) (mapEdge (id : Bool → Bool)) e}
    (E : CanonicalEquivalence (nerveMap (CategoryOfElements.π uliftFunctor.{1})) σ σ')
    (D : CanonicalEquivalence (nerveMap (CategoryOfElements.π uliftFunctor.{1})) τ τ') :
    ¬ E.IsPullPushOf D (singletons uliftFunctor.{1}) := fun H =>
  absurd (congrArg ULift.down (eq_of_isPullPushOf_singletons H (y := ⟨true⟩) (z := ⟨false⟩) rfl))
    Bool.false_ne_true

end Maps

/-- **Example with an equivalence of different functors**: over one object lie two isomorphic ones,
and the constant functors at them have a canonical equivalence, which is its own pull-push. -/
theorem exists_isPullPushOf_ne :
    ∃ (X S : SSet.{0}) (p : X ⟶ S) (s : S _⦋0⦌) (f : Edge s s) (σ : Edge.CompStruct f f f)
      (E : CanonicalEquivalence p σ σ), ι₀ ≫ E.hom ≠ ι₁ ≫ E.hom ∧
        E.IsPullPushOf E (Under.mk (𝟙 (Over.mk p))) := by
  let C := Codiscrete Bool
  let p : nerve C ⟶ nerve (Fin 1) := nerveMap ((Functor.const C).obj (0 : Fin 1))
  let s : (nerve (Fin 1)) _⦋0⦌ := nerveEquiv.symm 0
  let f : Edge s s := nerve.edgeMk (𝟙 (0 : Fin 1))
  obtain ⟨σ⟩ := (nerve.nonempty_compStruct_iff (𝟙 (0 : Fin 1)) (𝟙 _) (𝟙 _)).2 rfl
  have one {n : SimplexCategoryᵒᵖ} (a b : (nerve (Fin 1)).obj n) : a = b :=
    CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) fun _ _ _ => Subsingleton.elim _ _
  have eq {K : SSet.{0}} (a b : K ⟶ nerve (Fin 1)) : a = b :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => one _ _)
  have co (x : (nerve C) _⦋1⦌) : IsCoCartesianEdge p x := by
    obtain ⟨a, b, g, rfl⟩ := ComposableArrows.mk₁_surjective x
    exact (isCoCartesianEdge_nerveMap_mk₁_iff _ _).2 fun _ _ _ _ =>
      ⟨(), ⟨Subsingleton.elim _ _, rfl⟩, fun _ _ => rfl⟩
  have ca (x : (nerve C) _⦋1⦌) : SSet.IsCartesianEdge p x := by
    obtain ⟨a, b, g, rfl⟩ := ComposableArrows.mk₁_surjective x
    exact (isCartesianEdge_nerveMap_mk₁_iff _ _).2 fun _ _ _ _ =>
      ⟨(), ⟨Subsingleton.elim _ _, rfl⟩, fun _ _ => rfl⟩
  have hp : IsCoCartesianFibration p := ⟨innerFibration_nerveMap _, fun x _ _ => ⟨(nerve C).σ 0 x,
    δ_comp_σ_succ_apply (S := nerve C) 0 x, one _ _, co _⟩⟩
  have := hp.1
  have : InnerFibration (Under.mk (𝟙 (Over.mk p))).right.hom := this
  let G (b : Bool) : (fibre p s : SSet.{0}) ⟶ fibre p s :=
    Subcomplex.lift (SSet.const (nerveEquiv.symm (Codiscrete.mk b))) (range_le_fibre _ _ _ (eq _ _))
  have hG (b : Bool) : IsAssociatedFunctor p f (G b) :=
    ⟨(fibre p s).ι ▷ Δ[1] ≫ nerveHomotopy (F := 𝟭 C)
        (F' := (Functor.const C).obj (Codiscrete.mk b)) Codiscrete.natTrans,
      ⟨eq _ _, fun _ => co _⟩, by rw [ι₀_comp_assoc, ι₀_nerveHomotopy]; exact Category.comp_id _, by
        rw [ι₁_comp_assoc, ι₁_nerveHomotopy, nerveMap_const]
        exact (SSet.comp_const _ _).trans (Subcomplex.lift_ι _ _).symm⟩
  obtain ⟨c, hc⟩ := LanglandsTheory.exists_isCompositeTransport σ (hG true) (hG true)
  obtain ⟨c', hc'⟩ := LanglandsTheory.exists_isCompositeTransport σ (hG false) (hG false)
  obtain ⟨E, -, -, h₁, h₂, h₁', h₂'⟩ := LanglandsTheory.exists_canonicalEquivalence hp hc hc'
  refine ⟨_, _, p, s, f, σ, E, fun h => ?_, E.isPullPushOf (fun _ he => he) (fun _ _ _ _ => ca _) E⟩
  rw [E.ι₀_hom, E.ι₁_hom, h₁, h₂, h₁', h₂'] at h
  let x : (fibre p s : SSet.{0}) _⦋0⦌ :=
    ⟨nerveEquiv.symm (Codiscrete.mk true), (vertex_mem_fibre_iff _ _ _).2 (one _ _)⟩
  have e : (nerveEquiv.symm (Codiscrete.mk true) : (nerve C) _⦋0⦌) =
      nerveEquiv.symm (Codiscrete.mk false) :=
    congrArg (fun G : (fibre p s : SSet.{0}) ⟶ fibre p s => (G.app _ x).1) h
  exact absurd (congrArg Codiscrete.as (nerveEquiv.symm.injective e)) (by decide)

end SatakeTheory.PullPushSanity
