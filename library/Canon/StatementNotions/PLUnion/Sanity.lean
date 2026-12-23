import Canon.Lemmas.StatementNotions.BallRefinement.Fibres
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Corners
import Canon.Lemmas.StatementNotions.PLCollar.Examples
import Canon.Lemmas.StatementNotions.PLFields.Functions
import Canon.Lemmas.StatementNotions.PLFields.Homeomorphisms
import Canon.Lemmas.StatementNotions.PLFields.Points
import Canon.Lemmas.StatementNotions.PLManifold.Circle
import Canon.Lemmas.StatementNotions.PLTopology.Covers
import Canon.Lemmas.StatementNotions.PLUnion.GluedValues
import Canon.Lemmas.StatementNotions.PLUnion.SelfGluing
import Canon.StatementNotions.PLManifold.Sanity
import Canon.StatementNotions.PLUnion

/-!
# Tests for manifolds glued along a part of their boundaries

* A cylinder is glued from two adjacent ones, and a circle from two arcs.
* Gluing `M` and `M'` along `Y` is the same as gluing their disjoint union to itself along two
  copies of `Y`; the result is unique up to a unique homeomorphism.
* The boundary of the result consists of the rests of the two boundaries.
* A function on the boundary restricts to its values.  The restriction is unique, and a map whose
  image is not in the boundary has none.
* Boundary conditions that split along the boundary of `Y` correspond to pairs of fields on the
  rests that agree on the boundary of `Y`; if `Y` is closed, then all boundary conditions split.
* A boundary condition splits exactly if it is glued from a field on the boundary cut open along the
  boundary of `Y`; its two parts form that field.
* All functions on the boundary split, but labelled points do not if one of them lies on the
  boundary of `Y`.
* Gluing with corners: fields on `M` and `M'` are glued to a field with a given split boundary value
  exactly if they agree on `Y` and restrict to the parts of that value.  Every field with this
  boundary value is obtained so, up to extended isotopy.
* Any field on `M` that restricts to the rest of the boundary is glued to the product field of its
  restriction to `Y`.
* A small perturbation makes a boundary condition split.
* Gluing `M` and `M'` is the case of a disjoint union of gluing a manifold to itself, and that is
  gluing it to a cylinder along both ends.
-/

noncomputable section

namespace PLBlob.PLUnionSanity

open Set PLTopology

variable {k n : ℕ} {M M' W : Manifold (k + 1)} {Y : Manifold k}

/-- **A cylinder is glued from two adjacent ones** along the common end. -/
theorem exists_gluedAlong_cylinder (Y : Manifold k) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∃ G : GluedAlong (Y.cylinder (.mk hab)) (Y.cylinder (.mk hbc)) Y
      (Y.cylinder (.mk (hab.trans hbc))), (∀ q, (G.inl q).1 = q.1) ∧ ∀ q, (G.inr q).1 = q.1 := by
  obtain ⟨p, hp⟩ := Y.exists_endPart (.mk hab) (m := ⟨b, right_mem_Icc.2 hab.le⟩) (.inr rfl)
  obtain ⟨p', hp'⟩ := Y.exists_endPart (.mk hbc) (m := ⟨b, left_mem_Icc.2 hbc.le⟩) (.inl rfl)
  obtain ⟨e, e', he, he', h⟩ := Y.exists_isCover_cylinder hab hbc
  obtain rfl : p.incl = e := (Manifold.incl_injective _).comp_left (hp.trans he.symm)
  obtain rfl : p'.incl = e' := (Manifold.incl_injective _).comp_left (hp'.trans he'.symm)
  exact ⟨⟨p, p', _, _, h.isPL_left, h.isPL_right, h.injective_left, h.injective_right, h.mem_or_mem,
    h.eq_iff⟩, fun _ => rfl, fun _ => rfl⟩

/-- **A circle is glued from two arcs** along the ends of both. -/
theorem nonempty_gluedAlong_circle :
    Nonempty (GluedAlong interval interval interval.boundary square.boundary) :=
  have h := square.isCover_side (.refl _)
  ⟨⟨.whole _, .whole _, _, _, h.isPL_left, h.isPL_right, h.injective_left, h.injective_right,
    h.mem_or_mem, h.eq_iff⟩⟩

/-- A glued manifold is **glued from the disjoint union** along two copies of `Y`. -/
theorem exists_gluing (G : GluedAlong M M' Y W) {Z : Manifold (k + 1)} {i : M → Z} {j : M' → Z}
    (h : Manifold.IsSum i j) : ∃ g : Gluing Z W, g.seam = Y ∧ g.proj ∘ i = G.inl ∧
      g.proj ∘ j = G.inr :=
  ⟨gluingOfCover h G.isCover, rfl, funext (gluingOfCover_proj_left h _),
    funext (gluingOfCover_proj_right h _)⟩

/-- Conversely, gluing a disjoint union along two copies of `Y`, one in each summand, glues the
summands along `Y`. -/
theorem exists_gluedAlong {Z : Manifold (k + 1)} {i : M → Z} {j : M' → Z} (h : Manifold.IsSum i j)
    (g : Gluing Z W) (p : BoundaryPart M g.seam) (p' : BoundaryPart M' g.seam)
    (hp : ∀ y, i (M.incl (p.incl y)) = Z.incl (g.fst y))
    (hp' : ∀ y, j (M'.incl (p'.incl y)) = Z.incl (g.snd y)) :
    ∃ G : GluedAlong M M' g.seam W, G.inl = g.proj ∘ i ∧ G.inr = g.proj ∘ j := by
  have hne := IsSum.left_ne_right h
  refine ⟨⟨p, p', g.proj ∘ i, g.proj ∘ j, g.isPL_proj.comp h.isPL_left,
    g.isPL_proj.comp h.isPL_right, fun x y hxy => ?_, fun x y hxy => ?_, fun w => ?_,
    fun x y => ?_⟩, rfl, rfl⟩
  · rcases (g.proj_eq_iff _ _).1 hxy with h' | ⟨y, ⟨-, h'⟩ | ⟨h', -⟩⟩
    exacts [h.injective_left h', (hne _ _ (h'.trans (hp' y).symm)).elim,
      (hne _ _ (h'.trans (hp' y).symm)).elim]
  · rcases (g.proj_eq_iff _ _).1 hxy with h' | ⟨y, ⟨h', -⟩ | ⟨-, h'⟩⟩
    exacts [h.injective_right h', (hne _ _ ((hp y).trans h'.symm)).elim,
      (hne _ _ ((hp y).trans h'.symm)).elim]
  · obtain ⟨z, rfl⟩ := g.proj_surjective w
    rcases IsSum.exists_left_or_right h z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    exacts [.inl ⟨x, rfl⟩, .inr ⟨x, rfl⟩]
  · refine (g.proj_eq_iff _ _).trans ⟨?_, ?_⟩
    · rintro (h' | ⟨q, ⟨h₁, h₂⟩ | ⟨h₁, -⟩⟩)
      exacts [(hne _ _ h').elim, ⟨q, h.injective_left (h₁.trans (hp q).symm),
        h.injective_right (h₂.trans (hp' q).symm)⟩, (hne _ _ (h₁.trans (hp' q).symm)).elim]
    · rintro ⟨q, rfl, rfl⟩
      exact .inr ⟨q, .inl ⟨hp q, hp' q⟩⟩

/-- The glued manifold is **unique** up to a unique homeomorphism. -/
theorem existsUnique_homeo {W' : Manifold (k + 1)} (G : GluedAlong M M' Y W)
    (G' : GluedAlong M M' Y W') (h : G.left.incl = G'.left.incl)
    (h' : G.right.incl = G'.right.incl) :
    ∃! e : W.Homeo W', (∀ x, e (G.inl x) = G'.inl x) ∧ ∀ x, e (G.inr x) = G'.inr x := by
  have key {W W' : Manifold (k + 1)} (G : GluedAlong M M' Y W) (G' : GluedAlong M M' Y W')
      (h : G.left.incl = G'.left.incl) (h' : G.right.incl = G'.right.incl) :
      ∃ u : W → W', IsPL u ∧ (∀ x, u (G.inl x) = G'.inl x) ∧ ∀ x, u (G.inr x) = G'.inr x :=
    G.isCover.exists_desc G'.isPL_inl G'.isPL_inr fun y => by
      rw [h, h']
      exact G'.isCover.apply_eq y
  obtain ⟨u, hu, hul, hur⟩ := key G G' h h'
  obtain ⟨v, hv, hvl, hvr⟩ := key G' G h.symm h'.symm
  have hvu (w) : v (u w) = w := by
    rcases G.mem_or_mem w with ⟨x, rfl⟩ | ⟨x, rfl⟩
    exacts [(congrArg v (hul x)).trans (hvl x), (congrArg v (hur x)).trans (hvr x)]
  have huv (w) : u (v w) = w := by
    rcases G'.mem_or_mem w with ⟨x, rfl⟩ | ⟨x, rfl⟩
    exacts [(congrArg u (hvl x)).trans (hul x), (congrArg u (hvr x)).trans (hur x)]
  refine ⟨⟨⟨⟨u, v, hvu, huv⟩, hu.continuous, hv.continuous⟩, hu, hv⟩, ⟨hul, hur⟩, fun e he => ?_⟩
  ext1 w
  rcases G.mem_or_mem w with ⟨x, rfl⟩ | ⟨x, rfl⟩
  exacts [(he.1 x).trans (hul x).symm, (he.2 x).trans (hur x).symm]

/-- The boundary points of the glued manifold are those of `M` and of `M'` outside the interior of
`Y`. -/
theorem mem_range_incl_iff (G : GluedAlong M M' Y W) (w : W) : w ∈ range W.incl ↔
    (∃ x, G.inl (M.incl (G.left.restIncl x)) = w) ∨
      ∃ x, G.inr (M'.incl (G.right.restIncl x)) = w :=
  G.mem_range_incl

/-- A manifold with boundary points is not glued from two manifolds along their whole boundaries. -/
theorem isEmpty_of_whole (G : GluedAlong M M' Y W) (h : Function.Surjective G.left.incl)
    (h' : Function.Surjective G.right.incl) : IsEmpty W.boundary := by
  have key {M : Manifold (k + 1)} (p : BoundaryPart M Y) (h : Function.Surjective p.incl)
      (x : p.rest) : False := by
    have := p.range_restIncl.subset ⟨x, rfl⟩
    rwa [h.range_eq, compl_univ, closure_empty] at this
  exact ⟨fun w => (G.mem_range_incl.1 ⟨w, rfl⟩).elim (fun ⟨x, _⟩ => key _ h x)
    fun ⟨x, _⟩ => key _ h' x⟩

/-- Two intervals that are glued along both ends do not form an interval. -/
theorem isEmpty_gluedAlong_interval :
    IsEmpty (GluedAlong interval interval interval.boundary interval) := by
  have : Finite interval.boundary := .of_injective (β := ({0, 1} : Set ℝ))
    (fun x => ⟨interval.coord (interval.incl x), (interval.mem_range_incl_iff _).1 ⟨x, rfl⟩⟩)
    fun x y h => interval.incl_injective (interval.ext (congrArg Subtype.val h))
  have key (p : BoundaryPart interval interval.boundary) : Function.Surjective p.incl :=
    Finite.surjective_of_injective p.incl_injective
  have hx := (interval.mem_range_incl_iff (interval.mk 0 (by simp))).2 (.inl rfl)
  exact ⟨fun G => (isEmpty_of_whole G (key _) (key _)).false hx.choose⟩

/-! ### Boundary conditions -/

variable {S : SystemOfFields n} {l : ℕ} {X : Manifold (k + 1)} {Z : Manifold l} {f : Z → X}

/-- The restriction of a function on the boundary has its values. -/
theorem restrictsBd_functions_iff {T : Type} [Inhabited T] {c : (functions n T).Field X.boundary}
    {z : (functions n T).Field Z} :
    (functions n T).RestrictsBd f c z ↔ ∀ y, ∃ b, X.incl b = f y ∧ z.1 y = c.1 b := by
  constructor
  · rintro ⟨g, rfl, h⟩ y
    exact ⟨g y, rfl, congrFun h y⟩
  · intro h
    choose g hg hz using h
    exact ⟨g, funext hg, funext hz⟩

theorem restrictsBd_unique {c : S.Field X.boundary} {z z' : S.Field Z} (h : S.RestrictsBd f c z)
    (h' : S.RestrictsBd f c z') : z = z' := by
  obtain ⟨g, rfl, h⟩ := h
  obtain ⟨g', hg, h'⟩ := h'
  exact S.restricts_unique h (X.incl_injective.comp_left hg ▸ h')

/-- There is no restriction along a map with a value outside the boundary. -/
theorem not_restrictsBd {y : Z} (hy : f y ∉ range X.incl) (c : S.Field X.boundary)
    (z : S.Field Z) : ¬S.RestrictsBd f c z := by
  rintro ⟨g, rfl, -⟩
  exact hy ⟨g y, rfl⟩

/-- **Boundary conditions that split along the boundary of `Y`** are pairs of fields on the rests
that agree on the boundary of `Y`. -/
theorem existsUnique_splitBoundaryValue (G : GluedAlong M M' Y W) {ι : Y.bdry → G.left.rest}
    {ι' : Y.bdry → G.right.rest} (hι : ∀ y, G.left.restIncl (ι y) = G.left.incl (Y.bdryIncl y))
    (hι' : ∀ y, G.right.restIncl (ι' y) = G.right.incl (Y.bdryIncl y)) {r : S.Field G.left.rest}
    {r' : S.Field G.right.rest} {d : S.Field Y.bdry} (hr : S.Restricts ι r d)
    (hr' : S.Restricts ι' r' d) :
    ∃! c : S.SplitBoundaryValue G, c.left = r ∧ c.right = r' := by
  obtain ⟨c, rfl, rfl, -⟩ := G.exists_splitBoundaryValue hι hι' hr hr'
  exact ⟨c, ⟨rfl, rfl⟩, fun c' h => SystemOfFields.SplitBoundaryValue.ext_of_eq h.1 h.2⟩

/-- The fields on the rests agree on the boundary of `Y`. -/
theorem restricts_corner (G : GluedAlong M M' Y W) (c : S.SplitBoundaryValue G)
    {ι : Y.bdry → G.left.rest} (hι : ∀ y, G.left.restIncl (ι y) = G.left.incl (Y.bdryIncl y)) :
    S.Restricts ι c.left c.corner := by
  obtain ⟨g, hg, hgc⟩ := c.restricts_corner
  obtain ⟨β, hβ, hβc⟩ := c.restricts_left
  refine S.restricts_of_comp ((isPL_iff_val fun y => (congrArg Subtype.val (hι y)).symm).1
    (G.left.isPL_incl.comp Y.isPL_bdryIncl)) hβc ?_
  have : β ∘ ι = g := W.incl_injective.comp_left (funext fun y => ?_)
  · exact this ▸ hgc
  · exact (congrFun hβ (ι y)).trans ((congrArg (G.inl ∘ M.incl) (hι y)).trans (congrFun hg y).symm)

/-- The boundary of the union is glued from the disjoint union of the rests, along two copies of the
boundary of `Y`; **a boundary condition splits exactly if it is in the image of this gluing**. -/
theorem exists_gluing_rests (S : SystemOfFields n) {M M' W : Manifold (k + 2)}
    {Y Z : Manifold (k + 1)} (G : GluedAlong M M' Y W) {i : G.left.rest → Z} {j : G.right.rest → Z}
    (h : Manifold.IsSum i j) : ∃ g : Gluing Z W.boundary, g.seam = Y.bdry ∧
      W.incl ∘ g.proj ∘ i = G.inl ∘ M.incl ∘ G.left.restIncl ∧
      W.incl ∘ g.proj ∘ j = G.inr ∘ M'.incl ∘ G.right.restIncl ∧
      ∀ v : S.Field W.boundary,
        (∃ c : S.SplitBoundaryValue G, c.value = v) ↔ ∃ z, S.Restricts g.proj v z :=
  FurtherNotions.CutFields.exists_gluing S h

/-- The two parts of a boundary condition that splits form **the field cut open**, from which it is
glued. -/
theorem existsUnique_cut {M M' W : Manifold (k + 2)} {Y Z : Manifold (k + 1)}
    (G : GluedAlong M M' Y W) {i : G.left.rest → Z} {j : G.right.rest → Z}
    (h : Manifold.IsSum i j) {g : Gluing Z W.boundary}
    (hg : W.incl ∘ g.proj ∘ i = G.inl ∘ M.incl ∘ G.left.restIncl)
    (hg' : W.incl ∘ g.proj ∘ j = G.inr ∘ M'.incl ∘ G.right.restIncl) (c : S.SplitBoundaryValue G) :
    ∃! z, S.Restricts i z c.left ∧ S.Restricts j z c.right ∧ S.Restricts g.proj c.value z :=
  FurtherNotions.CutFields.existsUnique_restricts_proj h hg hg' c

theorem exists_restricts_of_isEmpty {X : Manifold k} {E : Manifold (k - 1)} [hE : IsEmpty E]
    (f : E → X) (x : S.Field X) : ∃ e, S.Restricts f x e := by
  have hk : k ≤ n := not_lt.1 fun h => (S.isEmpty_field X h).false x
  obtain ⟨e⟩ := S.nonempty_field E ((Nat.sub_le k 1).trans hk) hE
  refine ⟨e, ?_⟩
  cases k with
  | zero => exact SystemOfFields.restricts_of_isEmpty f x e
  | succ k =>
    have := S.restricts_comp (S.restricts_bd x)
      (SystemOfFields.restricts_of_isEmpty (isEmptyElim : E → X.boundary) (S.bd x) e)
    exact (funext isEmptyElim : _ = f) ▸ this

/-- A boundary condition splits in at most one way. -/
theorem value_injective (G : GluedAlong M M' Y W) :
    Function.Injective (SystemOfFields.SplitBoundaryValue.value : S.SplitBoundaryValue G → _) :=
  fun c c' h => SystemOfFields.SplitBoundaryValue.ext_of_eq
    (restrictsBd_unique (h ▸ c.restricts_left) c'.restricts_left)
    (restrictsBd_unique (h ▸ c.restricts_right) c'.restricts_right)

/-- If `Y` is closed, then **every boundary condition splits**, in a unique way. -/
theorem existsUnique_of_isEmpty (G : GluedAlong M M' Y W) [hY : IsEmpty Y.bdry]
    (v : S.Field W.boundary) : ∃! c : S.SplitBoundaryValue G, c.value = v := by
  obtain ⟨β, hβ, hβi, hβW⟩ := G.exists_restIncl
  obtain ⟨β', hβ', hβi', hβW'⟩ : ∃ β' : G.right.rest → W.boundary, IsPL β' ∧
    Function.Injective β' ∧ W.incl ∘ β' = G.inr ∘ M'.incl ∘ G.right.restIncl :=
      G.symm.exists_restIncl
  have h : Manifold.IsSum β β' := by
    refine ⟨hβ, hβ', hβi, hβi', disjoint_left.2 ?_, codisjoint_iff.2 (eq_univ_of_forall fun w =>
      (G.mem_range_incl.1 ⟨w, rfl⟩).imp
        (fun ⟨x, hx⟩ => ⟨x, W.incl_injective ((congrFun hβW x).trans hx)⟩)
        fun ⟨x, hx⟩ => ⟨x, W.incl_injective ((congrFun hβW' x).trans hx)⟩)⟩
    rintro _ ⟨x, rfl⟩ ⟨x', hx⟩
    obtain ⟨y, -⟩ := (G.inl_rest_eq_iff x x').1
      ((congrFun hβW x).symm.trans ((congrArg W.incl hx.symm).trans (congrFun hβW' x')))
    exact hY.false y
  obtain ⟨r, hr⟩ := S.exists_restricts_summand h v
  obtain ⟨r', hr'⟩ := S.exists_restricts_summand (IsSum.symm h) v
  obtain ⟨d, hd⟩ := exists_restricts_of_isEmpty (isEmptyElim : Y.bdry → G.left.rest) r
  exact ⟨⟨v, d, r, r', ⟨_, funext isEmptyElim, S.restricts_comp hr hd⟩, ⟨β, hβW, hr⟩,
    ⟨β', hβW', hr'⟩⟩, rfl, fun c hc => value_injective G hc⟩

/-- The boundary of `Y` lies in the boundary of the union. -/
theorem exists_incl_eq (G : GluedAlong M M' Y W) (y : Y.bdry) :
    ∃ b, W.incl b = G.inl (M.incl (G.left.incl (Y.bdryIncl y))) := by
  obtain ⟨ι, -, -, h⟩ := G.left.exists_corner
  exact G.mem_range_incl.2 (.inl ⟨ι y, congrArg (G.inl ∘ M.incl) ((h _ _).2 ⟨y, rfl, rfl⟩)⟩)

/-- **All functions on the boundary split**, whatever the boundary of `Y` is. -/
theorem existsUnique_functions {T : Type} [Inhabited T] (G : GluedAlong M M' Y W)
    (v : (functions n T).Field W.boundary) :
    ∃! c : (functions n T).SplitBoundaryValue G, c.value = v := by
  choose g hg using exists_incl_eq G
  obtain ⟨β, -, -, hβ⟩ := G.exists_restIncl
  obtain ⟨β', hβ'⟩ : ∃ β' : G.right.rest → W.boundary,
    W.incl ∘ β' = G.inr ∘ M'.incl ∘ G.right.restIncl := G.symm.exists_restIncl.imp fun _ h => h.2.2
  exact ⟨⟨v, ⟨v.1 ∘ g, (Nat.sub_le k 1).trans v.2⟩, ⟨v.1 ∘ β, v.2⟩, ⟨v.1 ∘ β', v.2⟩,
    ⟨g, funext hg, rfl⟩, ⟨β, hβ, rfl⟩, ⟨β', hβ', rfl⟩⟩, rfl, fun c hc => value_injective G hc⟩

/-- A labelled point **on the boundary of `Y` does not split**. -/
theorem exists_forall_value_ne {A : Type} [One A] [Nontrivial A] {M M' W : Manifold (n + 1)}
    {Y : Manifold n} (G : GluedAlong M M' Y W) (y : Y.bdry) :
    ∃ v : (points n A).Field W.boundary, ∀ c : (points n A).SplitBoundaryValue G, c.value ≠ v := by
  classical
  cases n with
  | zero => exact y.2.choose_spec.1.elim
  | succ n =>
    have := PLManifoldSanity.isEmpty_boundary_boundary W
    obtain ⟨b, hb⟩ := exists_incl_eq G y
    obtain ⟨a, ha⟩ := exists_ne (1 : A)
    refine ⟨⟨Pi.mulSingle b a, (finite_singleton b).subset Pi.mulSupport_mulSingle_subset,
      disjoint_right.2 fun _ ⟨q, _⟩ => isEmptyElim q, le_rfl, fun h => (h.ne rfl).elim⟩,
      fun c hc => ha ?_⟩
    obtain ⟨g, hg, h⟩ := c.restricts_corner
    have hb' : g y = b := W.incl_injective ((congrFun hg y).trans hb.symm)
    have := congrFun ((c.corner.2.2.2.2 n.lt_succ_self).symm.trans h) y
    rw [hc] at this
    simpa [hb'] using this.symm

/-! ### Gluing with corners -/

open SystemOfFields

/-- The boundary value of a field that is glued from fields on `M` and `M'` splits, if the two
fields restrict to the rests of the boundaries. -/
theorem exists_value_eq_bd (G : GluedAlong M M' Y W) {w : S.Field W} {x : S.Field M}
    {x' : S.Field M'} {r : S.Field G.left.rest} {r' : S.Field G.right.rest}
    (hx : S.Restricts G.inl w x) (hx' : S.Restricts G.inr w x')
    (hr : S.Restricts (M.incl ∘ G.left.restIncl) x r)
    (hr' : S.Restricts (M'.incl ∘ G.right.restIncl) x' r') :
    ∃ c : S.SplitBoundaryValue G, c.value = S.bd w ∧ c.left = r ∧ c.right = r' := by
  obtain ⟨y, hxy, -⟩ := exists_restricts_common_seam G.isCover hx hx'
  obtain ⟨d, hd⟩ := exists_restricts_bdryIncl y
  have hwd := S.restricts_comp hx (S.restricts_comp hxy hd)
  refine ⟨⟨S.bd w, d, r, r', ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · exact (restrictsBd_bd_iff (G.isPL_inl.comp (M.isPL_incl.comp (G.left.isPL_incl.comp
      Y.isPL_bdryIncl)))).2 ⟨exists_incl_eq G, hwd⟩
  · exact (restrictsBd_bd_iff (G.isPL_inl.comp (M.isPL_incl.comp G.left.isPL_restIncl))).2
      ⟨fun y => G.mem_range_incl.2 (.inl ⟨y, rfl⟩), S.restricts_comp hx hr⟩
  · exact (restrictsBd_bd_iff (G.isPL_inr.comp (M'.isPL_incl.comp G.right.isPL_restIncl))).2
      ⟨fun y => G.mem_range_incl.2 (.inr ⟨y, rfl⟩), S.restricts_comp hx' hr'⟩

/-- **Gluing with corners**: fields on `M` and `M'` are glued to a field with the boundary value
`c`, and to only one, exactly if they restrict to the parts of `c` on the rests of the boundaries
and to the same field on `Y`. -/
theorem existsUnique_glue_iff (G : GluedAlong M M' Y W) (c : S.SplitBoundaryValue G) (x : S.Field M)
    (x' : S.Field M') :
    (∃! w, S.bd w = c.value ∧ S.Restricts G.inl w x ∧ S.Restricts G.inr w x') ↔
      (S.Restricts (M.incl ∘ G.left.restIncl) x c.left ∧
        S.Restricts (M'.incl ∘ G.right.restIncl) x' c.right) ∧
        ∃ y, S.Restricts (M.incl ∘ G.left.incl) x y ∧
          S.Restricts (M'.incl ∘ G.right.incl) x' y := by
  constructor
  · rintro ⟨w, ⟨hw, hx, hx'⟩, -⟩
    have hl := c.restricts_left
    have hr := c.restricts_right
    rw [← hw] at hl hr
    obtain ⟨y, hy, hy'⟩ := exists_restricts_common_seam G.isCover hx hx'
    exact ⟨⟨S.restricts_of_comp (M.isPL_incl.comp G.left.isPL_restIncl) hx hl.restricts,
      S.restricts_of_comp (M'.isPL_incl.comp G.right.isPL_restIncl) hx' hr.restricts⟩, y, hy, hy'⟩
  · rintro ⟨⟨hr, hr'⟩, y, hy, hy'⟩
    obtain ⟨w, hx, hx'⟩ := exists_restricts_of_isCover G.isCover hy hy'
    obtain ⟨c', hc, hl, hr⟩ := exists_value_eq_bd G hx hx' hr hr'
    obtain rfl : c' = c := SplitBoundaryValue.ext_of_eq hl hr
    exact ⟨w, ⟨hc.symm, hx, hx'⟩, fun v hv => eq_of_restricts₂ G.mem_or_mem hv.2.1 hv.2.2 hx hx'⟩

/-- The field `x` is glued to **the product field** of its restriction `y` to `Y`, if its boundary
value splits along the boundary of `Y`. -/
theorem existsUnique_glue_product {J : OneBall} (G : GluedAlong M (Y.cylinder J) Y W)
    (hG : (Y.cylinder J).incl ∘ G.right.incl = Y.cylinderStart J) {x : S.Field M} {y : S.Field Y}
    {r : S.Field G.left.rest} (hy : S.Restricts (M.incl ∘ G.left.incl) x y)
    (hr : S.Restricts (M.incl ∘ G.left.restIncl) x r) :
    ∃ (c : S.SplitBoundaryValue G) (z : S.Field (Y.cylinder J)), c.left = r ∧
      S.Restricts (Y.cylinderProj J) y z ∧
        ∃! w, S.bd w = c.value ∧ S.Restricts G.inl w x ∧ S.Restricts G.inr w z := by
  have hk : k < n := by
    by_contra h
    exact (S.isEmpty_field M (by omega)).false x
  obtain ⟨z, hz⟩ := S.exists_restricts_product hk (.inl (Y.isProduct_cylinderProj J)) y
  obtain ⟨r', hr'⟩ := exists_restricts_rest_start hG hz
  have hy' : S.Restricts (Manifold.incl _ ∘ G.right.incl) z y :=
    hG ▸ restricts_cylinderEnd hz (.inl rfl)
  obtain ⟨w, hx, hw⟩ := exists_restricts_of_isCover G.isCover hy hy'
  obtain ⟨c, -, rfl, rfl⟩ := exists_value_eq_bd G hx hw hr hr'
  exact ⟨c, z, rfl, hz, (existsUnique_glue_iff G c x z).2 ⟨⟨hr, hr'⟩, y, hy, hy'⟩⟩

/-- **Every field with the boundary value `c` is glued from fields on `M` and `M'`**, up to extended
isotopy. -/
theorem exists_extendedIsotopic_glue (G : GluedAlong M M' Y W) (c : S.SplitBoundaryValue G)
    {w : S.Field W} (hw : S.bd w = c.value) : ∃ w' x x', ExtendedIsotopic S w w' ∧
      S.bd w' = c.value ∧ S.Restricts G.inl w' x ∧ S.Restricts G.inr w' x' := by
  obtain ⟨Z, i, j, h⟩ := exists_isSum M M'
  obtain ⟨R, r, a, b, hR, hr, hri, hra, hrb, hrr⟩ :=
    FurtherNotions.CutFields.exists_rest h G.left G.right
  let g := gluingOfCover h G.isCover
  have hi : g.proj ∘ i = G.inl := funext (gluingOfCover_proj_left h _)
  have hj : g.proj ∘ j = G.inr := funext (gluingOfCover_proj_right h _)
  obtain ⟨d, hd, hd'⟩ := S.exists_sum hR c.left c.right
  obtain ⟨w', x, hx, hww⟩ := S.exists_eqvGen_glue g w R r hr hri hrr ⟨d, by
    have hcl := c.restricts_left
    have hcr := c.restricts_right
    rw [← hw] at hcl hcr
    refine S.restricts_sum hR hd hd' ?_ ?_
    · exact (show g.proj ∘ Z.incl ∘ r ∘ a = G.inl ∘ M.incl ∘ G.left.restIncl from
        (congrArg ((g.proj ∘ Z.incl) ∘ ·) hra).trans
          (congrArg (· ∘ M.incl ∘ G.left.restIncl) hi)) ▸ hcl.restricts
    · exact (show g.proj ∘ Z.incl ∘ r ∘ b = G.inr ∘ M'.incl ∘ G.right.restIncl from
        (congrArg ((g.proj ∘ Z.incl) ∘ ·) hrb).trans
          (congrArg (· ∘ M'.incl ∘ G.right.restIncl) hj)) ▸ hcr.restricts⟩
  obtain ⟨z, hz⟩ := S.exists_restricts_summand h x
  obtain ⟨z', hz'⟩ := S.exists_restricts_summand (IsSum.symm h) x
  exact ⟨w', z, z', hww, (SystemOfFields.bd_eq_of_extendedIsotopic hww).symm.trans hw,
      hi ▸ S.restricts_comp hx hz, hj ▸ S.restricts_comp hx hz'⟩

/-- **Boundary conditions split after a small perturbation**: for every field `v` on the boundary
of the union there is a homeomorphism `e`, as near to the identity as desired, along which `v` is
pulled back to a boundary condition that splits. -/
theorem exists_splitBoundaryValue_near (G : GluedAlong M M' Y W) (v : S.Field W.boundary) {ε : ℝ}
    (hε : 0 < ε) : ∃ (e : W.boundary.Homeo W.boundary) (c : S.SplitBoundaryValue G),
      (∀ p, dist (e p) p < ε) ∧ S.Restricts e v c.value := by
  cases k with
  | zero =>
    have : IsEmpty Y.bdry := ⟨fun y => y.2.elim fun _ h => h.1⟩
    obtain ⟨c, rfl, -⟩ := existsUnique_of_isEmpty G v
    exact ⟨.refl _, c, fun p => (dist_self p).trans_lt hε, S.restricts_id _⟩
  | succ k =>
    obtain ⟨Z, i, j, h⟩ := exists_isSum G.left.rest G.right.rest
    obtain ⟨g, -, -, -, hg⟩ := exists_gluing_rests S G h
    obtain ⟨e, z, he, hz⟩ := S.exists_splitting_near g v ε hε
    have hv := S.restricts_map_symm e.symm v
    obtain ⟨c, hc⟩ := (hg _).2 ⟨z, S.restricts_of_comp g.isPL_proj hv hz⟩
    exact ⟨e, c, he, hc ▸ hv⟩

/-- **Labelled points split exactly if none of them lies on the boundary of `Y`.** -/
theorem exists_value_eq_points_iff {A : Type} [One A] {M M' W : Manifold (n + 1)} {Y : Manifold n}
    (G : GluedAlong M M' Y W) (v : (points n A).Field W.boundary) :
    (∃ c : (points n A).SplitBoundaryValue G, c.value = v) ↔ ∀ (y : Y.bdry) (b : W.boundary),
      W.incl b = G.inl (M.incl (G.left.incl (Y.bdryIncl y))) → v.1 b = 1 := by
  cases n with
  | zero =>
    have : IsEmpty Y.bdry := ⟨fun y => y.2.elim fun _ h => h.1⟩
    exact iff_of_true (existsUnique_of_isEmpty G v).exists isEmptyElim
  | succ n =>
    constructor
    · rintro ⟨c, rfl⟩ y b hb
      obtain ⟨g, hg, h⟩ := c.restricts_corner
      obtain rfl : g y = b := W.incl_injective ((congrFun hg y).trans hb.symm)
      exact (congrFun ((c.corner.2.2.2.2 n.lt_succ_self).symm.trans h) y).symm
    · intro H
      obtain ⟨Z, i, j, h⟩ := exists_isSum G.left.rest G.right.rest
      obtain ⟨g, -, hi, hj, hg⟩ := exists_gluing_rests (points (n + 1) A) G h
      have := PLManifoldSanity.isEmpty_boundary_boundary W
      have key (x x') (h : g.proj (i x) = g.proj (j x')) : v.1 (g.proj (i x)) = 1 := by
        obtain ⟨y, hy, -⟩ := (G.inl_rest_eq_iff x x').1
          ((congrFun hi x).symm.trans ((congrArg W.incl h).trans (congrFun hj x')))
        exact H y _ ((congrFun hi x).trans (congrArg (G.inl ∘ M.incl) hy))
      obtain ⟨z, hz⟩ := exists_eq_comp_proj g (w := v) (e := .refl _) (by
        rintro _ hp ⟨q, hq, rfl⟩
        refine hp (by_contra fun hv => ?_)
        refine isEmptyElim ((g.mem_range_incl_iff (x := q) fun q' hqq => ?_).2 hq).choose
        rcases IsSum.exists_left_or_right h q with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
          rcases IsSum.exists_left_or_right h q' with ⟨x', rfl⟩ | ⟨x', rfl⟩
        · exact congrArg i (G.left.restIncl_injective (M.incl_injective (G.inl_injective
            ((congrFun hi x).symm.trans ((congrArg W.incl hqq).trans (congrFun hi x'))))))
        · exact (hv (key x x' hqq)).elim
        · exact (hv (hqq ▸ key x' x hqq.symm)).elim
        · exact congrArg j (G.right.restIncl_injective (M'.incl_injective (G.inr_injective
            ((congrFun hj x).symm.trans ((congrArg W.incl hqq).trans (congrFun hj x')))))))
      exact (hg v).2 ⟨z, hz⟩

/-- The union of `M` and `M'` is their disjoint union `Z`, glued to itself.  **A boundary value on
`Z` glues to `v` exactly if `v` splits** into its restrictions to the rests, and its restrictions to
the two copies of `Y` agree. -/
theorem gluesTo_iff {S : SystemOfFields (n + 1)} {M M' W Z : Manifold (n + 1)} {Y : Manifold n}
    (G : GluedAlong M M' Y W) {i : M → Z} {j : M' → Z} (h : Manifold.IsSum i j)
    {b : S.Field Z.boundary} {v : S.Field W.boundary} :
    S.GluesTo (gluingOfCover h G.isCover) b v ↔
      (∃ y, S.Restricts (IsSum.boundaryLeft h ∘ G.left.incl) b y ∧
        S.Restricts (IsSum.boundaryLeft (IsSum.symm h) ∘ G.right.incl) b y) ∧
        ∃ c : S.SplitBoundaryValue G, c.value = v ∧
          S.Restricts (IsSum.boundaryLeft h ∘ G.left.restIncl) b c.left ∧
            S.Restricts (IsSum.boundaryLeft (IsSum.symm h) ∘ G.right.restIncl) b c.right :=
  FurtherNotions.CutFields.gluesTo_iff G h

/-- **Gluing a manifold to itself.**  Let `W` be `X`, glued to itself along two copies of `Y`.  With
a cylinder on `Y` in between, it is the union `V` of `X` and the cylinder.  If a field `w` on `W` is
glued from a field on `X` with the restriction `r` to the rest of the boundary, then the boundary
value of the corresponding field on `V` splits, and `r` is a part of it. -/
theorem exists_gluedAlong_self {X : Manifold (k + 1)} (g : Gluing X W) {Z : Manifold k}
    {i j : g.seam → Z} (h : Manifold.IsSum i j) (p : BoundaryPart X Z) (hi : p.incl ∘ i = g.fst)
    (hj : p.incl ∘ j = g.snd) :
    ∃ (V : Manifold (k + 1)) (G : GluedAlong X (g.seam.cylinder .unit) Z V) (π : V → W),
      (G.left = p ∧ π ∘ G.inl = g.proj ∧
        π ∘ G.inr = g.proj ∘ X.incl ∘ g.fst ∘ g.seam.cylinderProj .unit) ∧
      ∀ (w : S.Field W) (x : S.Field X) (r : S.Field G.left.rest), S.Restricts g.proj w x →
        S.Restricts (X.incl ∘ G.left.restIncl) x r →
          ∃ (c : S.SplitBoundaryValue G) (v : S.Field V), c.left = r ∧ S.bd v = c.value ∧
            S.Restricts π w v := by
  obtain ⟨V, G, π, rfl, hs, he, hr, -, hl, hr'⟩ := g.exists_gluedAlong h p hi hj
  refine ⟨V, G, π, ⟨rfl, hl, hr'⟩, fun w x r hx hxr => ?_⟩
  have hk : k < n := by
    by_contra h
    exact (S.isEmpty_field X (by omega)).false x
  obtain ⟨y, hy⟩ := S.exists_restricts_seam g w x hx
  have hwy := S.restricts_comp hx hy
  have hy' : S.Restricts (X.incl ∘ g.snd) x y :=
    S.restricts_of_comp (X.isPL_incl.comp g.isPL_snd) hx
      ((funext fun p => (g.proj_eq_iff _ _).2 (.inr ⟨p, .inl ⟨rfl, rfl⟩⟩) :
        g.proj ∘ X.incl ∘ g.fst = g.proj ∘ X.incl ∘ g.snd) ▸ hwy)
  obtain ⟨z, hz⟩ := S.exists_restricts_product hk (.inl (g.seam.isProduct_cylinderProj .unit)) y
  obtain ⟨t, ht, ht'⟩ := S.exists_sum h y y
  have hxt : S.Restricts (X.incl ∘ G.left.incl) x t := S.restricts_sum h ht ht'
    (congrArg (X.incl ∘ ·) hi ▸ hy) (congrArg (X.incl ∘ ·) hj ▸ hy')
  have hzt : S.Restricts (Manifold.incl _ ∘ G.right.incl) z t := S.restricts_sum h ht ht'
    (hs ▸ restricts_cylinderEnd hz (.inl rfl)) (he ▸ restricts_cylinderEnd hz (.inr rfl))
  obtain ⟨v, hvx, hvz⟩ := exists_restricts_of_isCover G.isCover hxt hzt
  obtain ⟨r', hr''⟩ := exists_restricts_rest_ends hr hz
  obtain ⟨c, hc, hcr, -⟩ := exists_value_eq_bd G hvx hvz hxr hr''
  have hwz := S.restricts_comp hwy hz
  exact ⟨c, v, hcr, hc.symm, restricts_of_isCover G.isCover hvx hvz (hl ▸ hx) (hr' ▸ hwz)⟩

end PLBlob.PLUnionSanity

end
