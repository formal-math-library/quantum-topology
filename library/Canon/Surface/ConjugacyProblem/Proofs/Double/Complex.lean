/-
The double of a simplicial complex along a subcomplex.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.FlagSubdivision
import Canon.Triangulation.Basic

/-!
# The double along a subcomplex

Let `F` be a finite family of faces and `A` a subfamily, both closed under faces.  Two copies of
the barycentric subdivision of `F`, with the faces of `A` shared, form a simplicial complex: its
vertices are the faces with a side, the side of a face of `A` being `false`, and its simplices
are the chains that lie on one side.  Its space is two copies of the space of `F` glued along
that of `A`.

* `DoubleVertex`, `doubleComplex`: the complex.
* `doubleFold`, `doubleEmb`, `doubleEmb_eq_iff`: the fold and the two copies.

This file contains lemmas and auxiliary definitions only.
-/

open AbstractSimplicialComplex Canon Set

namespace NormalSurfaces.Conjugacy

variable {V : Type*} [Fintype V] [DecidableEq V] (F A : PreAbstractSimplicialComplex V)

/-- The union of the closed faces of a family. -/
def faceSpace : Set (V → ℝ) := ⋃ s ∈ F.faces, closedFace s

/-- A vertex of the double: a face with a side, which is `false` on the common part. -/
def DoubleVertex : Type _ :=
  {p : Bool × Finset V // p.2 ∈ F.faces ∧ (p.2 ∈ A.faces → p.1 = false)}

noncomputable instance : Fintype (DoubleVertex F A) :=
  haveI : Finite (DoubleVertex F A) := Subtype.finite
  Fintype.ofFinite _

noncomputable instance : DecidableEq (DoubleVertex F A) := Classical.decEq _

/-- The double of the barycentric subdivision: chains of faces on one side. -/
def doubleComplex : AbstractSimplicialComplex (DoubleVertex F A) where
  faces := {s | s.Nonempty ∧ ∀ u ∈ s, ∀ v ∈ s, (u.1.2 ⊆ v.1.2 ∨ v.1.2 ⊆ u.1.2) ∧
    (u.1.2 ∈ A.faces ∨ v.1.2 ∈ A.faces ∨ u.1.1 = v.1.1)}
  isRelLowerSet_faces := fun {_} hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, fun u hu v hv => hs.2 u (hts hu) v (hts hv)⟩⟩
  singleton_mem _ := ⟨Finset.singleton_nonempty _, fun u hu v hv => by
    obtain rfl := Finset.mem_singleton.1 hu
    obtain rfl := Finset.mem_singleton.1 hv
    exact ⟨.inl Subset.rfl, .inr (.inr rfl)⟩⟩

/-- The space of the double. -/
abbrev DoubleSpace : Type _ := (doubleComplex F A).stdRealization

/-- The vertex lies on the side `k`. -/
def OnSide (k : Bool) (v : DoubleVertex F A) : Prop := v.1.2 ∈ A.faces ∨ v.1.1 = k

/-- The points of the side `k`. -/
def doubleSide (k : Bool) : Set (DoubleSpace F A) :=
  {y | ∀ v, y.1 v ≠ 0 → OnSide F A k v}

variable {F A}

omit [DecidableEq V] in
theorem nonneg_of_mem_doubleSpace (y : DoubleSpace F A) (v : DoubleVertex F A) : 0 ≤ y.1 v := by
  obtain ⟨s, -, hy⟩ := mem_iUnion₂.1 y.2
  exact hy.1.1 v

omit [DecidableEq V] in
theorem exists_support (y : DoubleSpace F A) : ∃ s ∈ (doubleComplex F A).faces,
    y.1 ∈ closedFace s ∧ ∀ v, y.1 v ≠ 0 → v ∈ s := by
  obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
  exact ⟨s, hs, hy, fun v hv => by_contra fun h => hv (hy.2 v h)⟩

omit [DecidableEq V] in
theorem chain_of_mem (y : DoubleSpace F A) {u v : DoubleVertex F A} (hu : y.1 u ≠ 0)
    (hv : y.1 v ≠ 0) : (u.1.2 ⊆ v.1.2 ∨ v.1.2 ⊆ u.1.2) ∧
      (u.1.2 ∈ A.faces ∨ v.1.2 ∈ A.faces ∨ u.1.1 = v.1.1) := by
  obtain ⟨s, hs, -, hsupp⟩ := exists_support y
  exact hs.2 u (hsupp u hu) v (hsupp v hv)

omit [DecidableEq V] in
theorem mem_doubleSide_or (y : DoubleSpace F A) :
    y ∈ doubleSide F A false ∨ y ∈ doubleSide F A true := by
  by_contra h
  simp only [doubleSide, mem_ofPred_eq, not_or, not_forall] at h
  obtain ⟨⟨u, hu, hu'⟩, v, hv, hv'⟩ := h
  simp only [OnSide, not_or, Bool.not_eq_false, Bool.not_eq_true] at hu' hv'
  rcases (chain_of_mem y hu hv).2 with h' | h' | h'
  · exact hu'.1 h'
  · exact hv'.1 h'
  · exact absurd (hu'.2.symm.trans (h'.trans hv'.2)) (by simp)

omit [DecidableEq V] in
theorem isClosed_doubleSide (k : Bool) : IsClosed (doubleSide F A k) := by
  have : doubleSide F A k = ⋂ (v : DoubleVertex F A) (_ : ¬ OnSide F A k v),
      {y : DoubleSpace F A | y.1 v = 0} := by
    ext y
    simp only [doubleSide, mem_ofPred_eq, mem_iInter]
    exact forall_congr' fun v => not_imp_comm
  rw [this]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply v).comp continuous_subtype_val) continuous_const

instance : CompactSpace (DoubleSpace F A) :=
  isCompact_iff_compactSpace.1 ((Set.toFinite _).isCompact_biUnion fun s _ =>
    (isCompact_stdSimplex ℝ _).of_isClosed_subset (by
      have : closedFace s = stdSimplex ℝ (DoubleVertex F A) ∩
          ⋂ (v : DoubleVertex F A) (_ : v ∉ s), {x | x v = 0} := by
        ext x
        simp only [closedFace, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      rw [this]
      exact (isClosed_stdSimplex ℝ _).inter (isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const)) fun _ hx => hx.1)

variable (F A) in
/-- The fold of the double, on coordinates. -/
noncomputable def foldCoord (y : DoubleVertex F A → ℝ) : V → ℝ :=
  ∑ v, y v • simplexBarycentre v.1.2

theorem continuous_foldCoord : Continuous (foldCoord F A) :=
  continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const

theorem foldCoord_mem (y : DoubleSpace F A) :
    ∃ t ∈ F.faces, foldCoord F A y.1 ∈ closedFace t ∧
      ((∀ v, y.1 v ≠ 0 → v.1.2 ∈ A.faces) → t ∈ A.faces) := by
  classical
  obtain ⟨s, hs, hys, -⟩ := exists_support y
  let s' := s.filter fun v => y.1 v ≠ 0
  have hne : s'.Nonempty := by
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hys.1.2.trans_ne one_ne_zero)
    exact ⟨v, Finset.mem_filter.2 ⟨by_contra fun h => hv (hys.2 v h), hv⟩⟩
  obtain ⟨t, ht, hmax⟩ := exists_forall_subset_of_chain (F := fun v : DoubleVertex F A => v.1.2)
    hne fun u hu v hv => (chain_of_mem y (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hv).2).1
  refine ⟨t.1.2, t.2.1, ⟨(convex_stdSimplex ℝ V).sum_mem (fun v _ => hys.1.1 v) hys.1.2 fun v _ =>
    (simplexBarycentre_mem_stdSimplex (F.isRelLowerSet_faces v.2.1).1).1, fun k hk => ?_⟩,
    fun h => h t (Finset.mem_filter.1 ht).2⟩
  rw [foldCoord, Finset.sum_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hv : y.1 v = 0
  · simp [hv]
  · have : v ∈ s' := Finset.mem_filter.2 ⟨by_contra fun h => hv (hys.2 v h), hv⟩
    simp [simplexBarycentre, show k ∉ v.1.2 from fun h => hk (hmax v this h)]

variable (F A) in
/-- The fold of the double. -/
noncomputable def doubleFold : C(DoubleSpace F A, faceSpace F) where
  toFun y := ⟨foldCoord F A y.1, mem_iUnion₂.2
    ⟨_, (foldCoord_mem y).choose_spec.1, (foldCoord_mem y).choose_spec.2.1⟩⟩
  continuous_toFun := (continuous_foldCoord.comp continuous_subtype_val).subtype_mk _

theorem exists_mem_doubleSide (k : Bool) (x : faceSpace F) :
    ∃ y ∈ doubleSide F A k, doubleFold F A y = x ∧
      (x.1 ∈ faceSpace A → ∀ v, y.1 v ≠ 0 → v.1.2 ∈ A.faces) := by
  classical
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 x.2
  obtain ⟨a, ha, hc, hsupp, hsum⟩ := exists_sum_smul_simplexBarycentre hxt.1.1
  have hface : ∀ S, a S ≠ 0 → S ∈ F.faces := fun S hS => (F.isRelLowerSet_faces ht).2
    (fun i hi => by_contra fun h => (hsupp S hS).2 i hi (hxt.2 i h)) (hsupp S hS).1
  let y : DoubleVertex F A → ℝ := fun v => if OnSide F A k v then a v.1.2 else 0
  have hy : ∀ v, y v ≠ 0 → OnSide F A k v ∧ a v.1.2 ≠ 0 := fun v hv => by
    simp only [y] at hv
    split_ifs at hv with h
    exacts [⟨h, hv⟩, absurd rfl hv]
  have hmk : ∀ S ∈ F.faces, ∃ v : DoubleVertex F A, OnSide F A k v ∧ v.1.2 = S := fun S hS => by
    by_cases h : S ∈ A.faces
    · exact ⟨⟨(false, S), hS, fun _ => rfl⟩, .inl h, rfl⟩
    · exact ⟨⟨(k, S), hS, fun h' => absurd h' h⟩, .inr rfl, rfl⟩
  have huniq : ∀ u v : DoubleVertex F A, OnSide F A k u → OnSide F A k v → u.1.2 = v.1.2 →
      u = v := fun u v hu hv e => by
    refine Subtype.ext (Prod.ext ?_ e)
    by_cases h : u.1.2 ∈ A.faces
    · rw [u.2.2 h, v.2.2 (e ▸ h)]
    · rw [hu.resolve_left h, hv.resolve_left (e ▸ h)]
  have hsumy : ∀ φ : Finset V → ℝ, (∀ S, a S = 0 → φ S = 0) →
      ∑ v : DoubleVertex F A, (if OnSide F A k v then φ v.1.2 else 0) = ∑ S, φ S := by
    intro φ hφ
    rw [← Finset.sum_filter, ← Finset.sum_image (f := φ) (g := fun v => v.1.2)
      fun u hu v hv e => huniq u v (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hv).2 e]
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => hφ S (by_contra fun h => hS ?_)
    obtain ⟨v, hv, rfl⟩ := hmk S (hface S h)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)
  have hfold : foldCoord F A y = x.1 := by
    funext i
    rw [← hsum]
    simp only [foldCoord, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hsumy (fun S => a S * simplexBarycentre S i) fun S h => by simp [h]]
    exact Finset.sum_congr rfl fun v _ => by
      simp only [y]
      split_ifs <;> simp
  have hone : ∑ v, y v = 1 := by
    simp only [y]
    rw [hsumy a fun _ h => h, ← hxt.1.2, ← hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : a S = 0
    · simp [hS]
    · rw [← Finset.mul_sum, (simplexBarycentre_mem_stdSimplex (hsupp S hS).1).1.2, mul_one]
  let s := Finset.univ.filter fun v => y v ≠ 0
  have hs : s ∈ (doubleComplex F A).faces := by
    refine ⟨?_, fun u hu v hv => ?_⟩
    · obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hone.trans_ne one_ne_zero)
      exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩⟩
    · obtain ⟨hu1, hu2⟩ := hy u (Finset.mem_filter.1 hu).2
      obtain ⟨hv1, hv2⟩ := hy v (Finset.mem_filter.1 hv).2
      refine ⟨hc.total hu2 hv2, ?_⟩
      rcases hu1 with h | h
      · exact .inl h
      rcases hv1 with h' | h'
      · exact .inr (.inl h')
      · exact .inr (.inr (h.trans h'.symm))
  have hmem : y ∈ (doubleComplex F A).stdRealization :=
    mem_iUnion₂.2 ⟨s, hs, ⟨fun v => by simp only [y]; split_ifs <;> simp [ha], hone⟩,
      fun v hv => by simpa [s] using hv⟩
  refine ⟨⟨y, hmem⟩, fun v hv => (hy v hv).1, Subtype.ext hfold, fun hxA v hv => ?_⟩
  obtain ⟨t', ht', hxt'⟩ := mem_iUnion₂.1 hxA
  exact (A.isRelLowerSet_faces ht').2
    (fun i hi => by_contra fun h => (hsupp _ (hy v hv).2).2 i hi (hxt'.2 i h))
    (hsupp _ (hy v hv).2).1

theorem injOn_doubleFold (k : Bool) : InjOn (doubleFold F A) (doubleSide F A k) := by
  classical
  intro y hy z hz h
  have hinj : Function.Injective fun v : {v : DoubleVertex F A // OnSide F A k v} => v.1.1.2 :=
    fun u v (e : u.1.1.2 = v.1.1.2) => by
      refine Subtype.ext (Subtype.ext (Prod.ext ?_ e))
      by_cases h : u.1.1.2 ∈ A.faces
      · rw [u.1.2.2 h, v.1.2.2 (e ▸ h)]
      · rw [u.2.resolve_left h, v.2.resolve_left (e ▸ h)]
  have hsum : ∀ w ∈ doubleSide F A k, foldCoord F A w.1 =
      ∑ v : {v : DoubleVertex F A // OnSide F A k v}, w.1 v.1 • simplexBarycentre v.1.1.2 :=
    fun w hw => by
      rw [foldCoord, ← Finset.sum_subtype (Finset.univ.filter (OnSide F A k)) (by simp)
        fun v => w.1 v • simplexBarycentre v.1.2]
      refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_).symm
      rw [show w.1 v = 0 from by_contra fun hne =>
        hv (Finset.mem_filter.2 ⟨Finset.mem_univ v, hw v hne⟩), zero_smul]
  have e := eq_of_sum_smul_simplexBarycentre_comp hinj (fun v => (F.isRelLowerSet_faces v.1.2.1).1)
    (a := fun v => y.1 v.1) (b := fun v => z.1 v.1) (fun v => nonneg_of_mem_doubleSpace y v.1)
    (fun v => nonneg_of_mem_doubleSpace z v.1) (fun _ _ hu hv => (chain_of_mem y hu hv).1)
    (fun _ _ hu hv => (chain_of_mem z hu hv).1)
    (by rw [← hsum y hy, ← hsum z hz]; exact congrArg Subtype.val h)
  refine Subtype.ext (funext fun v => ?_)
  by_cases hv : OnSide F A k v
  · exact congrFun e ⟨v, hv⟩
  · rw [show y.1 v = 0 from by_contra fun hne => hv (hy v hne),
      show z.1 v = 0 from by_contra fun hne => hv (hz v hne)]

variable (F A) in
/-- The side `k` of the double is a copy of the space. -/
noncomputable def sideHomeomorph (k : Bool) : doubleSide F A k ≃ₜ faceSpace F :=
  haveI : CompactSpace (doubleSide F A k) :=
    isCompact_iff_compactSpace.1 (isClosed_doubleSide k).isCompact
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun y : doubleSide F A k => doubleFold F A y.1)
    ⟨fun y z h => Subtype.ext (injOn_doubleFold k y.2 z.2 h), fun x =>
      let ⟨y, hy, hx, _⟩ := exists_mem_doubleSide k x
      ⟨⟨y, hy⟩, hx⟩⟩) ((doubleFold F A).continuous.comp continuous_subtype_val)

variable (F A) in
/-- The copy `k` of the space in the double. -/
noncomputable def doubleEmb (k : Bool) : C(faceSpace F, DoubleSpace F A) :=
  ⟨fun x => ((sideHomeomorph F A k).symm x).1,
    continuous_subtype_val.comp (sideHomeomorph F A k).symm.continuous⟩

theorem doubleEmb_mem (k : Bool) (x : faceSpace F) : doubleEmb F A k x ∈ doubleSide F A k :=
  ((sideHomeomorph F A k).symm x).2

@[simp]
theorem doubleFold_doubleEmb (k : Bool) (x : faceSpace F) :
    doubleFold F A (doubleEmb F A k x) = x :=
  (sideHomeomorph F A k).apply_symm_apply x

theorem doubleEmb_doubleFold {k : Bool} {y : DoubleSpace F A} (hy : y ∈ doubleSide F A k) :
    doubleEmb F A k (doubleFold F A y) = y :=
  injOn_doubleFold k (doubleEmb_mem k _) hy (doubleFold_doubleEmb k _)

theorem doubleEmb_surjective (y : DoubleSpace F A) :
    ∃ k x, doubleEmb F A k x = y :=
  (mem_doubleSide_or y).elim (fun h => ⟨_, _, doubleEmb_doubleFold h⟩)
    fun h => ⟨_, _, doubleEmb_doubleFold h⟩

/-- The copies meet exactly in the common part. -/
theorem doubleEmb_eq_iff {k l : Bool} {x y : faceSpace F} :
    doubleEmb F A k x = doubleEmb F A l y ↔ x = y ∧ (k = l ∨ x.1 ∈ faceSpace A) := by
  constructor
  · intro h
    have hxy : x = y := by simpa using congrArg (doubleFold F A) h
    refine ⟨hxy, or_iff_not_imp_left.2 fun hkl => ?_⟩
    subst hxy
    have hx : ∀ v, (doubleEmb F A k x).1 v ≠ 0 → v.1.2 ∈ A.faces := fun v hv => by
      rcases doubleEmb_mem k x v hv with h1 | h1
      · exact h1
      rcases doubleEmb_mem l x v (h ▸ hv) with h2 | h2
      · exact h2
      · exact absurd (h1.symm.trans h2) hkl
    obtain ⟨t, -, hxt, htA⟩ := foldCoord_mem (doubleEmb F A k x)
    refine mem_iUnion₂.2 ⟨t, htA hx, ?_⟩
    have e : foldCoord F A (doubleEmb F A k x).1 = x.1 :=
      congrArg Subtype.val (doubleFold_doubleEmb k x)
    exact e ▸ hxt
  · rintro ⟨rfl, rfl | hA⟩
    · rfl
    obtain ⟨y, hy, hxy, hyA⟩ := exists_mem_doubleSide k x
    conv_lhs => rw [← hxy, doubleEmb_doubleFold hy]
    conv_rhs => rw [← hxy, doubleEmb_doubleFold fun v hv => .inl (hyA hA v hv)]

end NormalSurfaces.Conjugacy
