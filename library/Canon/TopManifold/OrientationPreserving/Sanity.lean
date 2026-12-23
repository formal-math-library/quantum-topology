/-
Tests for oriented topological manifolds and orientation-preserving maps.
-/
import Canon.TopManifold.OrientationPreserving
import Canon.TopManifold.Orientation.Sanity
import Canon.Lemmas.Supplements.TopManifold.Disconnected
import Canon.Lemmas.FurtherNotions.LocalPreservation.Basic
import Canon.Lemmas.FurtherNotions.LocalPreservation.Covering
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.InversionReverses
import Canon.Lemmas.TopManifold.PreservesOnOpen
import Canon.Published3.Manifold.TopologicalOrientation.Sanity

/-!
# Tests for oriented manifolds and `TopManifold.Orientation.PreservesOn`

* Examples of oriented manifolds: Euclidean space in every dimension, which is not compact, the
  closed half-space, which has a boundary, two copies of Euclidean space, which are not connected,
  and the empty space (`exists_orientedManifold_euclideanSpace`,
  `exists_orientedManifold_halfSpace`, `exists_orientedManifold_not_preconnected`,
  `exists_orientedManifold_isEmpty`).  Non-examples: a point in positive dimension and an
  uncountable set in dimension zero (`not_exists_orientedManifold_punit`,
  `not_exists_orientedManifold_uncountable`).
* Laws: the identity of an oriented manifold preserves orientation and determines it
  (`preservesOn_id`, `preservesOn_id_univ_iff`); composites, restrictions to subsets, changes
  outside the set and reversal of both orientations keep preservation (`PreservesOn.comp`,
  `PreservesOn.mono`, `PreservesOn.congr`, `PreservesOn.neg`); the source and one map determine
  the values of the target orientation (`PreservesOn.val_eq_val`).  On sets without interior
  points nothing is asked (`preservesOn_of_forall_notMem`).
* Existence: an open embedding pulls every orientation back to one that it preserves
  (`exists_orientation_preservesOn`).
* Values: the reflection of `ℝⁿ` carries an orientation to its negative and does not preserve it
  (`preservesOn_reflect`, `not_preservesOn_reflect`); the inversion in the unit sphere does the
  same on the punctured space (`preservesOn_inversion`).
* Coverings: apart from injectivity preservation is a local condition, and in this local form every
  local homeomorphism preserves exactly one orientation of its source, also when it is not
  injective (`FurtherNotions.LocalPreservation.Sanity`).
* Smooth manifolds: a diffeomorphism preserves the orientations in local homology exactly when it
  preserves the orientations of the tangent spaces, `Manifold.Orientation.Preserves`
  (`preservesOn_univ_iff_preserves`).
* Oriented homeomorphism is an equivalence relation (`homeomorphic_refl`, `homeomorphic_symm`,
  `homeomorphic_trans`); both orientations of `ℝⁿ`, `n > 0`, give homeomorphic oriented
  manifolds, and the two orientations of a point do not (`homeomorphic_euclideanSpace_neg`,
  `not_homeomorphic_point_neg`).
-/

namespace TopManifold

open AlgebraicTopology Set Topology DoubleModels

section Laws

variable {n : ℕ} {M N P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  {o o₁ : Orientation n M} {o' o'₁ : Orientation n N} {o'' : Orientation n P}
  {f : M → N} {U V : Set M}

/-- The interior points in an open set form an open subset of the interior. -/
theorem isOpenEmbedding_val_of_isOpen (hU : IsOpen U) :
    IsOpenEmbedding (Subtype.val :
      {x : ↥(manifoldInterior n M) // (x : M) ∈ U} → ↥(manifoldInterior n M)) :=
  (hU.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal

/-- **Property.**  Preservation in its pushed-forward form: a class on any space `Q` over the
interior points in the open set `U` which maps to the orientation of the source maps to that of
the target. -/
theorem PreservesOn.map_eq [T2Space M] (h : o.PreservesOn o' f U) (hU : IsOpen U) {Q : Type}
    [TopologicalSpace Q] (c : Q → ↥(manifoldInterior n M)) (hc : Continuous c)
    (hci : Function.Injective c) (hcU : ∀ q, (c q : M) ∈ U) (g : Q → ↥(manifoldInterior n N))
    (hg : Continuous g) (hgi : Function.Injective g) (hgc : ∀ q, (g q : N) = f (c q)) (q : Q)
    (β : homologyAlong ℤ ({q} : Set Q) n)
    (hβ : (homologyAlong.map ℤ c hc hci q n).hom β = (o.toFun (c q)).val) :
    (homologyAlong.map ℤ g hg hgi q n).hom β = (o'.toFun (g q)).val := by
  obtain ⟨hm, hfc, hfi, hα⟩ := (Orientation.preservesOn_iff_of_isOpen hU).1 h
  let d : Q → {x : ↥(manifoldInterior n M) // (x : M) ∈ U} := fun q => ⟨c q, hcU q⟩
  have hd : Continuous d := hc.subtype_mk _
  have hdi : Function.Injective d := fun a b hab => hci (congrArg Subtype.val hab)
  obtain ⟨α, hα₁, hα₂⟩ := hα (d q)
  have hαβ : α = (homologyAlong.map ℤ d hd hdi q n).hom β :=
    (homologyAlong.bijective_map ℤ _ (isOpenEmbedding_val_of_isOpen hU) (d q) n).1
      (hα₁.trans (hβ.symm.trans (homologyAlong.map_map ℤ d hd hdi Subtype.val
        continuous_subtype_val Subtype.val_injective q n β).symm))
  rw [hαβ, homologyAlong.map_map] at hα₂
  have key : ∀ (g₁ : Q → ↥(manifoldInterior n N)) (_ : g₁ = g) (h₁ : Continuous g₁)
      (h₁i : Function.Injective g₁),
      (homologyAlong.map ℤ g₁ h₁ h₁i q n).hom β = (o'.toFun (g₁ q)).val →
        (homologyAlong.map ℤ g hg hgi q n).hom β = (o'.toFun (g q)).val := by
    rintro g₁ rfl _ _ h'
    exact h'
  exact key _ (funext fun q => Subtype.ext (hgc q).symm) _ _ hα₂

/-- **Property.**  The identity preserves every orientation on every set, open or not. -/
theorem preservesOn_id [T2Space M] (o : Orientation n M) (U : Set M) :
    o.PreservesOn o id U := by
  refine ⟨fun x _ => x.2, continuous_subtype_val, Subtype.val_injective, fun x => ?_⟩
  obtain ⟨α, hα⟩ :=
    (homologyAlong.bijective_map ℤ _
      (isOpenEmbedding_val_of_isOpen (isOpen_interior (s := U))) x n).2 (o.toFun x.1).val
  exact ⟨α, hα, hα⟩

/-- **Property.**  The identity preserves two orientations exactly when they are equal. -/
theorem preservesOn_id_univ_iff [T2Space M] :
    o.PreservesOn o₁ id univ ↔ o = o₁ := by
  refine ⟨fun h => (orientation_eq_iff o o₁).2 fun x => ?_, fun h => h ▸ preservesOn_id o univ⟩
  have e := homologyAlong.map_eq_of_eq_id ℤ (id : ↥(manifoldInterior n M) → _) continuous_id
    Function.injective_id (fun _ => rfl) (i := n) (fun y => (o.toFun y).val) x
  exact e.symm.trans (PreservesOn.map_eq h isOpen_univ id
    continuous_id Function.injective_id (fun _ => trivial) id continuous_id Function.injective_id
    (fun _ => rfl) x (o.toFun x).val e)

/-- **Property.**  Preservation on a larger set gives preservation on every subset. -/
theorem PreservesOn.mono [T2Space M] (h : o.PreservesOn o' f V) (hUV : U ⊆ V) :
    o.PreservesOn o' f U := by
  obtain ⟨hm, hfc, hfi, hα⟩ := h
  let d : {x : ↥(manifoldInterior n M) // (x : M) ∈ interior U} →
      {x : ↥(manifoldInterior n M) // (x : M) ∈ interior V} :=
    fun x => ⟨x.1, interior_mono hUV x.2⟩
  have hd : Continuous d := continuous_subtype_val.subtype_mk _
  have hdi : Function.Injective d := fun a b hab => Subtype.ext (congrArg (·.1) hab)
  refine ⟨fun x hx => hm x (interior_mono hUV hx), hfc.comp hd, hfi.comp hdi, fun x => ?_⟩
  obtain ⟨β, hβ⟩ := (homologyAlong.bijective_map ℤ _
    (isOpenEmbedding_val_of_isOpen (isOpen_interior (s := U))) x n).2 (o.toFun x.1).val
  exact ⟨β, hβ, PreservesOn.map_eq (Orientation.preservesOn_interior.2 ⟨hm, hfc, hfi, hα⟩)
    isOpen_interior Subtype.val continuous_subtype_val Subtype.val_injective
    (fun y => interior_mono hUV y.2) _ _ _ (fun _ => rfl) x β hβ⟩

/-- **Property.**  Only the values of the map on the set matter. -/
theorem PreservesOn.congr {f' : M → N} (h : o.PreservesOn o' f U) (hff : ∀ x ∈ U, f x = f' x) :
    o.PreservesOn o' f' U := by
  obtain ⟨hm, hfc, hfi, hα⟩ := h
  have hm' : ∀ x : ↥(manifoldInterior n M), (x : M) ∈ interior U → f' x ∈ manifoldInterior n N :=
    fun x hx => hff x (interior_subset hx) ▸ hm x hx
  have e : (fun x : {x : ↥(manifoldInterior n M) // (x : M) ∈ interior U} =>
      (⟨f x.1, hm x.1 x.2⟩ : ↥(manifoldInterior n N))) =
      fun x => (⟨f' x.1, hm' x.1 x.2⟩ : ↥(manifoldInterior n N)) :=
    funext fun x => Subtype.ext (hff _ (interior_subset x.2))
  refine ⟨hm', e ▸ hfc, e ▸ hfi, fun x => ?_⟩
  obtain ⟨α, h₁, h₂⟩ := hα x
  have key : ∀ (g g' : {x : ↥(manifoldInterior n M) // (x : M) ∈ interior U} → ↥(manifoldInterior n N))
      (_ : g = g') (hg : Continuous g) (hgi : Function.Injective g) (hg' : Continuous g')
      (hgi' : Function.Injective g'),
      (homologyAlong.map ℤ g hg hgi x n).hom α = (o'.toFun (g x)).val →
        (homologyAlong.map ℤ g' hg' hgi' x n).hom α = (o'.toFun (g' x)).val := by
    rintro g g' rfl _ _ _ _ h'
    exact h'
  exact ⟨α, h₁, key _ _ e hfc hfi _ _ h₂⟩

/-- **Property.**  Composites of orientation-preserving maps preserve orientation. -/
theorem PreservesOn.comp [T2Space N] {g : N → P} {V : Set N} (h : o.PreservesOn o' f U)
    (h' : o'.PreservesOn o'' g V) (hV : IsOpen V) (hUV : MapsTo f U V) :
    o.PreservesOn o'' (g ∘ f) U := by
  obtain ⟨hm, hfc, hfi, hα⟩ := h
  obtain ⟨hm', hgc, hgi, hα'⟩ := (Orientation.preservesOn_iff_of_isOpen hV).1 h'
  let d : {x : ↥(manifoldInterior n M) // (x : M) ∈ interior U} →
      {x : ↥(manifoldInterior n N) // (x : N) ∈ V} :=
    fun x => ⟨⟨f x.1, hm x.1 x.2⟩, hUV (interior_subset x.2)⟩
  have hd : Continuous d := hfc.subtype_mk _
  have hdi : Function.Injective d := fun a b hab => hfi (congrArg (·.1) hab)
  refine ⟨fun x hx => hm' ⟨f x, hm x hx⟩ (hUV (interior_subset hx)), hgc.comp hd, hgi.comp hdi, fun x => ?_⟩
  obtain ⟨α, h₁, h₂⟩ := hα x
  exact ⟨α, h₁, PreservesOn.map_eq ((Orientation.preservesOn_iff_of_isOpen hV).2 ⟨hm', hgc, hgi, hα'⟩) hV
    (fun y : {x : ↥(manifoldInterior n M) // (x : M) ∈ interior U} =>
      (⟨f y.1, hm y.1 y.2⟩ : ↥(manifoldInterior n N))) hfc hfi
    (fun y => hUV (interior_subset y.2)) _ (hgc.comp hd) (hgi.comp hdi) (fun _ => rfl) x α h₂⟩

/-- **Property.**  Reversing both orientations keeps preservation. -/
theorem PreservesOn.neg (h : o.PreservesOn o' f U) (ho : ∀ x, (o₁.toFun x).val = -(o.toFun x).val)
    (ho' : ∀ y, (o'₁.toFun y).val = -(o'.toFun y).val) : o₁.PreservesOn o'₁ f U := by
  obtain ⟨hm, hfc, hfi, hα⟩ := h
  refine ⟨hm, hfc, hfi, fun x => ?_⟩
  obtain ⟨α, h₁, h₂⟩ := hα x
  exact ⟨-α, by rw [map_neg, h₁, ho], by rw [map_neg, h₂, ho']⟩

/-- **Property.**  The orientation of the source and the map determine that of the target at the
image points. -/
theorem PreservesOn.val_eq_val [T2Space M] (h : o.PreservesOn o' f U) (h₁ : o.PreservesOn o'₁ f U)
    (hU : IsOpen U) (x : ↥(manifoldInterior n M)) (hx : (x : M) ∈ U) :
    ∃ hy : f x ∈ manifoldInterior n N,
      (o'.toFun ⟨f x, hy⟩).val = (o'₁.toFun ⟨f x, hy⟩).val := by
  obtain ⟨hm, hfc, hfi, hα⟩ := (Orientation.preservesOn_iff_of_isOpen hU).1 h
  obtain ⟨hm₁, hfc₁, hfi₁, hα₁⟩ := (Orientation.preservesOn_iff_of_isOpen hU).1 h₁
  obtain ⟨α, a₁, a₂⟩ := hα ⟨x, hx⟩
  obtain ⟨β, b₁, b₂⟩ := hα₁ ⟨x, hx⟩
  have e : α = β := (homologyAlong.bijective_map ℤ _ (isOpenEmbedding_val_of_isOpen hU) ⟨x, hx⟩ n).1
    (a₁.trans b₁.symm)
  exact ⟨hm x hx, a₂.symm.trans (e ▸ b₂)⟩

/-- **Degenerate case.**  On a set without interior points nothing is asked of the map: boundary
points play no part. -/
theorem preservesOn_of_forall_notMem (o : Orientation n M) (o' : Orientation n N) (f : M → N)
    (hU : ∀ x ∈ U, x ∉ manifoldInterior n M) : o.PreservesOn o' f U := by
  have : IsEmpty {x : ↥(manifoldInterior n M) // (x : M) ∈ interior U} :=
    ⟨fun x => hU _ (interior_subset x.2) x.1.2⟩
  exact ⟨fun x hx => (hU _ (interior_subset hx) x.2).elim, continuous_of_discreteTopology,
    fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- An open embedding preserves and reflects interior points. -/
theorem mem_manifoldInterior_iff_of_isOpenEmbedding (hf : IsOpenEmbedding f) (x : M) :
    f x ∈ manifoldInterior n N ↔ x ∈ manifoldInterior n M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [manifoldInterior_zero, manifoldInterior_zero]
    simp
  · have : NeZero n := ⟨hn.ne'⟩
    rw [manifoldInterior_eq_compl_boundary, manifoldInterior_eq_compl_boundary, mem_compl_iff,
      mem_compl_iff, mem_boundary_iff_of_isOpenEmbedding hf]

/-- The interior of a Hausdorff space with an orientation is regular: it has charts. -/
theorem regularSpace_interior_of_orientation [T2Space M] (o : Orientation n M) :
    RegularSpace ↥(manifoldInterior n M) := by
  choose e he using exists_chart_of_orientation o
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) ↥(manifoldInterior n M) :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := fun x => mem_range_self x }
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) ↥(manifoldInterior n M)
  infer_instance

/-- **Existence.**  An open embedding into an oriented Hausdorff space preserves some orientation
of its source. -/
theorem exists_orientation_preservesOn [T2Space N] (hf : IsOpenEmbedding f)
    (o' : Orientation n N) : ∃ o : Orientation n M, o.PreservesOn o' f univ := by
  have : T2Space M := hf.isEmbedding.t2Space
  let g : ↥(manifoldInterior n M) → ↥(manifoldInterior n N) :=
    fun x => ⟨f x, (mem_manifoldInterior_iff_of_isOpenEmbedding hf x.1).2 x.2⟩
  have e : manifoldInterior n M = f ⁻¹' manifoldInterior n N :=
    Set.ext fun x => (mem_manifoldInterior_iff_of_isOpenEmbedding hf x).symm
  have hg : IsOpenEmbedding g :=
    ((manifoldInterior n N).restrictPreimage_isOpenEmbedding hf).comp
      (Homeomorph.setCongr e).isOpenEmbedding
  have := regularSpace_interior_of_orientation o'
  obtain ⟨ρ, hρ⟩ := exists_rOrientation_of_orientation o'
  obtain ⟨ρ₁, hρ₁⟩ := ROrientation.exists_map_eq g hg ρ
  have hchart : ∀ x : ↥(manifoldInterior n M),
      ∃ e : OpenPartialHomeomorph ↥(manifoldInterior n M) (EuclideanSpace ℝ (Fin n)),
        x ∈ e.source := fun x => by
    obtain ⟨φ, hφ⟩ := exists_chart_of_orientation o' (g x)
    have : Nonempty ↥(manifoldInterior n M) := ⟨x⟩
    exact ⟨(hg.toOpenPartialHomeomorph g).trans φ, ⟨mem_univ x, hφ⟩⟩
  obtain ⟨o, ho⟩ := exists_orientation_of_rOrientation hchart ρ₁
  refine ⟨o, (Orientation.preservesOn_iff_of_isOpen isOpen_univ).2 ⟨fun x _ => (g x).2, hg.continuous.comp continuous_subtype_val,
    hg.injective.comp Subtype.val_injective, fun x => ?_⟩⟩
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ _
    (isOpenEmbedding_val_of_isOpen (U := (univ : Set M)) isOpen_univ) x n).2 (o.toFun x.1).val
  refine ⟨α, hα, ?_⟩
  have h₁ := hρ₁ x.1
  rw [← ho, hρ, ← hα, homologyAlong.map_map] at h₁
  exact h₁

end Laws

section Euclidean

variable {n : ℕ}

/-- On Euclidean spaces preservation may be checked on the classes of the whole space: with
families `ν`, `ν'` to which the inclusions of the interior carry the orientations, it is enough
that every class over `ν` is carried by the map to `ν'`. -/
theorem preservesOn_euclidean {o o' : Orientation n (EuclideanSpace ℝ (Fin n))}
    {ν ν' : ∀ x, homologyAlong ℤ ({x} : Set (EuclideanSpace ℝ (Fin n))) n}
    (hν : ∀ x, (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x
      n).hom (o.toFun x).val = ν x.1)
    (hν' : ∀ x, (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x
      n).hom (o'.toFun x).val = ν' x.1)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hc : Continuous fun v : U => f v.1) (hi : Function.Injective fun v : U => f v.1)
    (h : ∀ (v : U) (α : homologyAlong ℤ ({v} : Set U) n),
      (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective v n).hom α =
          ν v.1 →
        (homologyAlong.map ℤ _ hc hi v n).hom α = ν' (f v.1)) :
    o.PreservesOn o' f U := by
  have hint : ∀ y : EuclideanSpace ℝ (Fin n), y ∈ manifoldInterior n (EuclideanSpace ℝ (Fin n)) :=
    fun y => by rw [manifoldInterior_euclideanSpace]; trivial
  let φ : {x : ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))) // x.1 ∈ U} → U :=
    fun x => ⟨x.1.1, x.2⟩
  have hφ : Continuous φ := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hφi : Function.Injective φ := fun a b hab =>
    Subtype.ext (Subtype.ext (congrArg (fun v : U => v.1) hab))
  let g : {x : ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))) // x.1 ∈ U} →
      ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))) := fun x => ⟨f x.1.1, hint _⟩
  have hg : Continuous g := (hc.comp hφ).subtype_mk _
  have hgi : Function.Injective g := fun a b hab => hφi (hi (congrArg Subtype.val hab))
  refine (Orientation.preservesOn_iff_of_isOpen hU).2 ⟨fun x _ => hint _, hg, hgi, fun x => ?_⟩
  obtain ⟨α, hα⟩ :=
    (homologyAlong.bijective_map ℤ _ (isOpenEmbedding_val_of_isOpen hU) x n).2 (o.toFun x.1).val
  refine ⟨α, hα, ?_⟩
  have h₁ := h (φ x) ((homologyAlong.map ℤ φ hφ hφi x n).hom α) (by
    rw [← hν, ← hα, homologyAlong.map_map, homologyAlong.map_map]
    rfl)
  rw [homologyAlong.map_map, ← hν' ⟨f x.1.1, hint _⟩] at h₁
  have hopen : IsOpen (manifoldInterior n (EuclideanSpace ℝ (Fin n))) :=
    manifoldInterior_euclideanSpace n ▸ isOpen_univ
  change (homologyAlong.map ℤ g hg hgi x n).hom α = (o'.toFun (g x)).val
  refine (homologyAlong.bijective_map ℤ _ hopen.isOpenEmbedding_subtypeVal (g x) n).1 ?_
  rw [homologyAlong.map_map ℤ g hg hgi Subtype.val continuous_subtype_val Subtype.val_injective x n α]
  exact h₁

variable [NeZero n] {o o₁ : Orientation n (EuclideanSpace ℝ (Fin n))}

/-- **Value.**  The reflection in a coordinate hyperplane carries an orientation of `ℝⁿ` to its
negative. -/
theorem preservesOn_reflect (ho : ∀ x, (o₁.toFun x).val = -(o.toFun x).val) :
    o.PreservesOn o₁ (reflect n) univ := by
  obtain ⟨ν, hν⟩ := exists_rOrientation_of_manifoldInterior_eq_univ
    (manifoldInterior_euclideanSpace n) o
  refine preservesOn_euclidean (ν := fun x => (ν.toFun x).val) (ν' := fun x => -(ν.toFun x).val) hν
    (fun x => by rw [ho, map_neg, hν]) isOpen_univ
    ((continuous_reflect n).comp continuous_subtype_val)
    ((reflect_injective n).comp Subtype.val_injective) fun v α hα => ?_
  change _ = (ν.toFun v.1).val at hα
  rw [← ν.map_reflect v.1, ← hα, homologyAlong.map_map]
  rfl

/-- **Value.**  The inversion in the unit sphere carries an orientation of `ℝⁿ`, on the punctured
space, to its negative. -/
theorem preservesOn_inversion (ho : ∀ x, (o₁.toFun x).val = -(o.toFun x).val) :
    o.PreservesOn o₁ (EuclideanGeometry.inversion 0 1) {0}ᶜ := by
  obtain ⟨ν, hν⟩ := exists_rOrientation_of_manifoldInterior_eq_univ
    (manifoldInterior_euclideanSpace n) o
  refine preservesOn_euclidean (ν := fun x => (ν.toFun x).val) (ν' := fun x => -(ν.toFun x).val) hν
    (fun x => by rw [ho, map_neg, hν]) isOpen_compl_singleton
    (Continuous.inversion continuous_const continuous_const continuous_subtype_val fun v => v.2)
    ((EuclideanGeometry.inversion_injective _ one_ne_zero).comp Subtype.val_injective)
    fun v α hα => ?_
  exact IsLocallyConsistent.map_inversion ν.isLocallyConsistent _ _ v α hα

/-- **Non-example.**  The reflection does not preserve an orientation of `ℝⁿ`. -/
theorem not_preservesOn_reflect (o : Orientation n (EuclideanSpace ℝ (Fin n))) :
    ¬ o.PreservesOn o (reflect n) univ := by
  intro h
  obtain ⟨o₁, ho₁⟩ := exists_orientation_neg o
  let x : ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))) :=
    ⟨0, by rw [manifoldInterior_euclideanSpace]; trivial⟩
  obtain ⟨hy, e⟩ := PreservesOn.val_eq_val h (preservesOn_reflect ho₁) isOpen_univ x trivial
  obtain ⟨φ, hφ⟩ := exists_chart_of_orientation o ⟨_, hy⟩
  exact neg_localOrientation_int_ne φ hφ (o.toFun ⟨_, hy⟩) ((ho₁ _).symm.trans e.symm)

end Euclidean

section Oriented

variable {n : ℕ} {A B C : OrientedManifold.{0} n}

/-- The carrier of an oriented manifold is a Hausdorff space. -/
theorem OrientedManifold.t2Space (A : OrientedManifold.{0} n) : T2Space A.carrier :=
  A.isTopologicalManifold.t2Space

/-- **Example.**  Euclidean space is an oriented manifold in every dimension, and for `n > 0` it
is not compact. -/
theorem exists_orientedManifold_euclideanSpace (n : ℕ) :
    ∃ A : OrientedManifold.{0} n, Nonempty (A.carrier ≃ₜ EuclideanSpace ℝ (Fin n)) ∧
      (0 < n → ¬ CompactSpace A.carrier) := by
  obtain ⟨o⟩ := nonempty_orientation_euclideanSpace n
  refine ⟨⟨EuclideanSpace ℝ (Fin n), IsTopologicalManifold.of_chartedSpace_euclideanSpace, o⟩,
    ⟨Homeomorph.refl _⟩, fun hn h => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact hn)
  exact (NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin n))).noncompact_univ
    h.isCompact_univ

/-- **Example (with boundary).**  The closed half-space is an oriented manifold. -/
theorem exists_orientedManifold_halfSpace (n : ℕ) [NeZero n] :
    ∃ A : OrientedManifold.{0} n, Nonempty (A.carrier ≃ₜ EuclideanHalfSpace n) := by
  obtain ⟨o⟩ := nonempty_orientation_halfSpace n
  have : T2Space (EuclideanHalfSpace n) :=
    (isClosedEmbedding_halfSpace_val n).isEmbedding.t2Space
  have : SecondCountableTopology (EuclideanHalfSpace n) :=
    (isClosedEmbedding_halfSpace_val n).isEmbedding.secondCountableTopology
  exact ⟨⟨EuclideanHalfSpace n, IsTopologicalManifold.of_chartedSpace, o⟩, ⟨Homeomorph.refl _⟩⟩

/-- **Example (not connected).**  Two copies of Euclidean space are an oriented manifold in every
dimension. -/
theorem exists_orientedManifold_not_preconnected (n : ℕ) :
    ∃ A : OrientedManifold.{0} n, Nonempty (A.carrier ≃ₜ EuclideanSpace ℝ (Fin n) × Bool) ∧
      ¬ PreconnectedSpace A.carrier :=
  Supplements.exists_orientedManifold_two_sheets n

/-- **Example (empty).**  The empty space is an oriented manifold in every dimension. -/
theorem exists_orientedManifold_isEmpty (n : ℕ) :
    ∃ A : OrientedManifold.{0} n, IsEmpty A.carrier :=
  Supplements.exists_orientedManifold_isEmpty n

/-- **Non-example.**  No oriented manifold of positive dimension is a single point. -/
theorem not_exists_orientedManifold_punit (n : ℕ) [NeZero n] :
    ¬ ∃ A : OrientedManifold.{0} n, Nonempty (PUnit.{1} ≃ₜ A.carrier) := by
  rintro ⟨A, ⟨h⟩⟩
  have := A.t2Space
  obtain ⟨o, -⟩ := exists_orientation_preservesOn h.isOpenEmbedding A.orientation
  exact (isEmpty_orientation_punit n).false o

/-- **Property.**  An oriented manifold of dimension zero is countable. -/
theorem countable_carrier_of_dim_zero (A : OrientedManifold.{0} 0) : Countable A.carrier :=
  A.isTopologicalManifold.countable

/-- In dimension zero every choice of generators of the local homology groups of a discrete space
is an orientation, so there is one. -/
theorem exists_orientation_of_discreteTopology {X : Type} [TopologicalSpace X] [DiscreteTopology X]
    (μ : ∀ x : ↥(manifoldInterior 0 X), LocalOrientation ℤ 0 ↥(manifoldInterior 0 X) x) :
    ∃ o : Orientation 0 X, ∀ x, (o.toFun x).val = (μ x).val :=
  exists_orientation_of_isLocallyConsistent exists_chart_zero_of_discreteTopology _
    (fun x => (μ x).span_eq_top) fun x => ⟨{x}, isOpen_discrete _, rfl, (μ x).val, fun y hy => by
      obtain rfl : y = x := hy
      rw [homologyAlong.restrict_self]
      rfl⟩

/-- In dimension zero a discrete space has an orientation. -/
theorem nonempty_orientation_of_discreteTopology (X : Type) [TopologicalSpace X]
    [DiscreteTopology X] : Nonempty (Orientation 0 X) := by
  have hμ : ∀ x : ↥(manifoldInterior 0 X),
      Nonempty (LocalOrientation ℤ 0 ↥(manifoldInterior 0 X) x) := fun x => by
    obtain ⟨e, he⟩ := exists_chart_zero_of_discreteTopology x
    obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e he
      finrank_euclideanSpace_fin
    exact ⟨⟨μ₀, (span_singleton_eq_top_iff_bijective_smul h₀ μ₀).2 h₀⟩⟩
  obtain ⟨o, -⟩ := exists_orientation_of_discreteTopology fun x => (hμ x).some
  exact ⟨o⟩

/-- **Non-example.**  An uncountable discrete space has an orientation of dimension zero and is
not the space of an oriented manifold. -/
theorem not_exists_orientedManifold_uncountable {X : Type} [TopologicalSpace X]
    [DiscreteTopology X] [Uncountable X] :
    Nonempty (Orientation 0 X) ∧ ¬ ∃ A : OrientedManifold.{0} 0, Nonempty (X ≃ₜ A.carrier) := by
  refine ⟨nonempty_orientation_of_discreteTopology X, ?_⟩
  rintro ⟨A, ⟨h⟩⟩
  have := countable_carrier_of_dim_zero A
  exact not_countable (h.injective.countable)

/-- **Property.**  Oriented homeomorphism is reflexive. -/
theorem homeomorphic_refl (A : OrientedManifold.{0} n) : A.Homeomorphic A :=
  have := A.t2Space
  ⟨Homeomorph.refl _, preservesOn_id A.orientation univ⟩

/-- **Property.**  Oriented homeomorphism is transitive. -/
theorem homeomorphic_trans (h : A.Homeomorphic B) (h' : B.Homeomorphic C) : A.Homeomorphic C := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  have := B.t2Space
  have hfg := PreservesOn.comp hf hg isOpen_univ (mapsTo_univ _ _)
  exact ⟨f.trans g, hfg⟩

/-- **Property.**  Oriented homeomorphism is symmetric. -/
theorem homeomorphic_symm (h : A.Homeomorphic B) : B.Homeomorphic A := by
  obtain ⟨f, hf⟩ := h
  have := A.t2Space
  have := B.t2Space
  obtain ⟨o, ho⟩ := exists_orientation_preservesOn f.symm.isOpenEmbedding A.orientation
  have h' : A.orientation.PreservesOn B.orientation f univ := hf
  have hid : o.PreservesOn B.orientation id univ := by
    refine PreservesOn.congr (PreservesOn.comp ho h' isOpen_univ (mapsTo_univ _ _))
      fun x _ => f.apply_symm_apply x
  obtain rfl := preservesOn_id_univ_iff.1 hid
  exact ⟨f.symm, ho⟩

/-- **Value.**  The two orientations of `ℝⁿ`, `n > 0`, give homeomorphic oriented manifolds. -/
theorem homeomorphic_euclideanSpace_neg [NeZero n]
    {o o₁ : Orientation n (EuclideanSpace ℝ (Fin n))}
    (ho : ∀ x, (o₁.toFun x).val = -(o.toFun x).val) :
    OrientedManifold.Homeomorphic
      ⟨EuclideanSpace ℝ (Fin n), IsTopologicalManifold.of_chartedSpace_euclideanSpace, o⟩
      ⟨EuclideanSpace ℝ (Fin n), IsTopologicalManifold.of_chartedSpace_euclideanSpace, o₁⟩ :=
  ⟨reflectHomeomorph n, preservesOn_reflect ho⟩

/-- **Non-example.**  A positive and a negative point are not homeomorphic as oriented
manifolds. -/
theorem not_homeomorphic_point_neg {o o₁ : Orientation 0 (EuclideanSpace ℝ (Fin 0))}
    (ho : ∀ x, (o₁.toFun x).val = -(o.toFun x).val) :
    ¬ OrientedManifold.Homeomorphic
      ⟨EuclideanSpace ℝ (Fin 0), IsTopologicalManifold.of_chartedSpace_euclideanSpace, o⟩
      ⟨EuclideanSpace ℝ (Fin 0), IsTopologicalManifold.of_chartedSpace_euclideanSpace, o₁⟩ := by
  rintro ⟨h, hh⟩
  have hid : o.PreservesOn o₁ id univ :=
    PreservesOn.congr hh fun x _ => Subsingleton.elim _ _
  obtain rfl := preservesOn_id_univ_iff.1 hid
  exact orientation_neg_ne o o ⟨0, by rw [manifoldInterior_zero]; trivial⟩ (ho _) rfl

end Oriented

section Smooth

open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H H' : Type} [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E H'} {M N : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I 1 M] [BoundarylessManifold I M] [TopologicalSpace N] [T2Space N]
  [ChartedSpace H' N] [IsManifold I' 1 N] [BoundarylessManifold I' N] {n : ℕ}

/-- **Property (link with `Manifold.Orientation.Preserves`).**  Let `M` and `N` be smooth manifolds
without boundary, of dimension `n ≠ 0`, and let `μ` and `μ'` be the orientations in local homology
that belong to the orientations `o` and `o'` of the tangent spaces.  A diffeomorphism from `M` onto
`N` preserves `μ` and `μ'` exactly when its differential carries `o` to `o'` at every point. -/
theorem preservesOn_univ_iff_preserves (hn : Module.finrank ℝ E = n) (h0 : n ≠ 0)
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' N} {μ : Orientation n M}
    {μ' : Orientation n N} (h : Published3.IsTopologicalOrientation o μ)
    (h' : Published3.IsTopologicalOrientation o' μ') (φ : M ≃ₘ^1⟮I, I'⟯ N) :
    μ.PreservesOn μ' φ univ ↔ o.Preserves o' φ :=
  Published3.TopologicalOrientationSanity.preservesOn_iff hn h0 h h' φ

end Smooth

end TopManifold

namespace FurtherNotions.LocalPreservation.Sanity

open Set TopManifold Topology

variable {n : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {f : M → N}

/-- **Property.**  Apart from injectivity, preservation is a local condition: a map preserves
orientation on a set exactly when it is injective on the interior points in the interior of the set
and preserves orientation near each of them. -/
theorem preservesOn_iff_injOn_and_forall_exists [T2Space M] {o : Orientation n M}
    {o' : Orientation n N} {U : Set M} :
    o.PreservesOn o' f U ↔ InjOn f (interior U ∩ manifoldInterior n M) ∧
      ∀ x ∈ interior U ∩ manifoldInterior n M, ∃ V, IsOpen V ∧ x ∈ V ∧ o.PreservesOn o' f V :=
  preservesOn_iff

/-- **Existence (coverings).**  A local homeomorphism, for instance a covering, preserves near every
point exactly one orientation of its source. -/
theorem existsUnique_forall_exists_preservesOn [T2Space M] [T2Space N] (hf : IsLocalHomeomorph f)
    (o' : Orientation n N) :
    ∃! o : Orientation n M, ∀ x, ∃ V, IsOpen V ∧ x ∈ V ∧ o.PreservesOn o' f V :=
  existsUnique_orientation_of_isLocalHomeomorph hf o'

/-- **Value (coverings).**  The projection of two copies of `ℝⁿ` onto `ℝⁿ` preserves orientation
near every point.  On the whole of its source it does not, because there it is not injective. -/
theorem exists_preservesOn_two_sheets (n : ℕ) :
    ∃ (o : Orientation n (EuclideanSpace ℝ (Fin n) × Bool))
      (o' : Orientation n (EuclideanSpace ℝ (Fin n))),
      (∀ x, ∃ V, IsOpen V ∧ x ∈ V ∧ o.PreservesOn o' Prod.fst V) ∧
        ¬ o.PreservesOn o' Prod.fst univ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hs : ∀ b : Bool, IsOpenEmbedding fun x : E => (x, b) := fun b =>
    .of_continuous_injective_isOpenMap (by fun_prop) (fun x y h => congrArg Prod.fst h)
      fun U hU => by simpa [← Set.prod_singleton] using hU.prod (isOpen_discrete {b})
  have hp : IsLocalHomeomorph (Prod.fst : E × Bool → E) :=
    isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x =>
      have hU : IsOpen {y : E × Bool | y.2 = x.2} := (isOpen_discrete {x.2}).preimage continuous_snd
      ⟨_, hU.mem_nhds rfl, .of_continuous_injective_isOpenMap
        (continuous_fst.comp continuous_subtype_val)
        (fun y z h => Subtype.ext (Prod.ext h (y.2.trans z.2.symm))) (isOpenMap_fst.domRestrict hU)⟩
  obtain ⟨o'⟩ := nonempty_orientation_euclideanSpace n
  obtain ⟨o, ho, -⟩ := existsUnique_forall_exists_preservesOn hp o'
  refine ⟨o, o', ho, fun h => ?_⟩
  have hI : ∀ b, ((0 : E), b) ∈ interior univ ∩ manifoldInterior n (E × Bool) := fun b =>
    ⟨by simp, (mem_manifoldInterior_iff_of_isOpenEmbedding (hs b) 0).2
      (by rw [manifoldInterior_euclideanSpace]; trivial)⟩
  exact absurd ((preservesOn_iff_injOn_and_forall_exists.1 h).1 (hI true) (hI false) rfl) (by simp)

end FurtherNotions.LocalPreservation.Sanity
