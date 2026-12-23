import Canon.AlgebraicTopology.Operad.LittleDisks.Disk
import Canon.Tangle.Higher.Empty
import Canon.Lemmas.Tangle.Higher.AffineFamily
import Mathlib.CategoryTheory.Types.Basic

/-!
# The action of the little disks on framed tangles in a disk

Let `D` be the open unit disk of `ℝ^r` and let `r + k` be the ambient dimension.  The framed
`k`-dimensional tangles in `D` are the tangles of `HigherTangle.Tang r 0 k` lying over `D`.  A
family of rectilinear embeddings of `D` in itself with pairwise disjoint images places tangles
with common intervals side by side in `D`.  These operations are assembled into one functor on
the category of operators of the little `r`-disks operad, taken with smooth families of
configurations as its simplices; this is the `E_r`-monoidal structure of the tangles in `D`.

The category `HigherTangle.DiskOperators r` is the category of elements over `Δ` of the
simplicially enriched category of operators: an object is a simplicial degree with a finite
index set, and a morphism changes the degree and applies an operator.  A functor out of it to
multisimplicial sets is thus a simplicially enriched functor from the category of operators to
multisimplicial spaces, and its functoriality is the compatibility with operadic composition.

## Main definitions

* `HigherTangle.DiskFamily r l`: smooth families of rectilinear embeddings of `D` in itself.
* `HigherTangle.DiskOperator r l m p`: the `l`-simplices of operators from `m` inputs to `p`
  outputs.
* `HigherTangle.DiskOperators r`: the category of operators, over all simplicial degrees.
* `HigherTangle.DiskTuple`: tuples of tangles in `D` with common intervals.
* `HigherTangle.littleDisksTang r k`: the action, as a functor on the category of operators.
-/

namespace HigherTangle

open CategoryTheory HigherBord

/-- A smooth family over the extended simplex of rectilinear embeddings `v ↦ a v + b` of the
unit disk of `ℝ^r` in itself: the radius and the centre of the embedding are smooth functions of
the parameter. -/
def DiskFamily (r l : ℕ) : Type :=
  {d : ExtSimplex l → Operad.LittleDisk (EuclideanSpace ℝ (Fin r)) //
    ExtSimplex.IsSmooth (fun s => (d s).radius) ∧
      ExtSimplex.IsSmooth fun s => (d s).centre.ofLp}

namespace DiskFamily

/-- The embedding at each parameter, by its radius and centre. -/
abbrev disk {r l : ℕ} (d : DiskFamily r l) :
    ExtSimplex l → Operad.LittleDisk (EuclideanSpace ℝ (Fin r)) :=
  d.1

/-- Two families with the same embeddings are equal. -/
@[ext]
theorem ext {r l : ℕ} {d d' : DiskFamily r l} (h : d.disk = d'.disk) : d = d' :=
  Subtype.ext h

variable {r e n l m l' : ℕ} {kk kk' : Fin (e + n) → ℕ}

/-- The constant family at the identity of the disk. -/
protected noncomputable def id (r l : ℕ) : DiskFamily r l :=
  ⟨fun _ => ⟨1, 0, one_pos, by simp, fun _ => rfl⟩, ExtSimplex.isSmooth_const _,
    ExtSimplex.isSmooth_const _⟩

/-- The pointwise composite of two families: `d` followed by `d'`. -/
noncomputable def comp (d' d : DiskFamily r l) : DiskFamily r l :=
  ⟨fun s => (d'.disk s).comp (d.disk s), d'.2.1.mul d.2.1,
    (d'.2.1.smul d.2.2).add d'.2.2⟩

/-- The family pulled back along a map of vertex sets. -/
def restrict (φ : Fin (m + 1) → Fin (l + 1)) (d : DiskFamily r l) : DiskFamily r m :=
  ⟨fun s => d.disk (ExtSimplex.map φ s), d.2.1.comp_map φ, d.2.2.comp_map φ⟩

/-- The radii and the coordinates of the centres are at most one. -/
theorem exists_bound (d : DiskFamily r l) :
    ∃ C, ∀ s, (d.disk s).radius ≤ C ∧ ‖(d.disk s).centre.ofLp‖ ≤ C := by
  refine ⟨1, fun s => ⟨?_, ?_⟩⟩
  · linarith [(d.disk s).radius_add_norm_le, norm_nonneg (d.disk s).centre]
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have h := PiLp.norm_apply_le (d.disk s).centre i
    linarith [(d.disk s).radius_add_norm_le, (d.disk s).radius_pos]

/-- The image of a family of framed tangles under a family of rectilinear embeddings, member by
member, with the framing carried along. -/
noncomputable def move (d : DiskFamily r l) (σ : TangSimplex r e n kk l) :
    TangSimplex r e n kk l :=
  σ.affineAlong (fun s => (d.disk s).radius) (fun s => (d.disk s).centre.ofLp) d.2.1
    (fun s => (d.disk s).radius_pos) d.2.2 d.exists_bound

end DiskFamily

/-- `σ` is a part of `ρ`: its manifold is contained in that of `ρ` and is framed as there. -/
def TangSimplex.IsPart {r e n l : ℕ} {kk : Fin (e + n) → ℕ} (σ ρ : TangSimplex r e n kk l) :
    Prop :=
  σ.M ⊆ ρ.M ∧ ∀ s v (hv : v ∈ fibre σ.M s) (hv' : v ∈ fibre ρ.M s) t,
    (ρ.framing s).toFun ⟨v, hv'⟩ t = (σ.framing s).toFun ⟨v, hv⟩ t

/-- All members of the family lie over the open unit disk of `ℝ^r`. -/
def TangSimplex.InDisk {r e n l : ℕ} {kk : Fin (e + n) → ℕ} (σ : TangSimplex r e n kk l) : Prop :=
  ∀ x ∈ σ.M, WithLp.toLp 2 x.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin r)) 1

namespace DiskFamily

variable {r e n l m l' : ℕ} {kk kk' : Fin (e + n) → ℕ}

/-- Moving by the identity changes nothing. -/
theorem id_move (σ : TangSimplex r e n kk l) : (DiskFamily.id r l).move σ = σ := by
  refine TangSimplex.ext_framing (PBordSimplex.ext rfl ?_) fun s v hv hv' t => ?_
  · ext x
    change (((1 : ℝ)⁻¹ • (x.1 - (0 : EuclideanSpace ℝ (Fin r)).ofLp), x.2) : Total r _ l) ∈ σ.M ↔ _
    simp
  · have h0 : affinePullbackVec (1 : ℝ) one_ne_zero (0 : EuclideanSpace ℝ (Fin r)).ofLp v = v := by
      ext i
      rcases i with i | j <;> simp
    change RealGrassmannian.mapEquiv _
      ((σ.framing s).toFun ⟨affinePullbackVec (1 : ℝ) one_ne_zero _ v, _⟩ t) = _
    rw [RealGrassmannian.mapEquiv_of_forall_apply_eq _ fun z => by
      ext i
      rcases i with i | j <;> simp [DiskFamily.id]]
    exact σ.framing_congr_point s h0 _ hv' t

/-- Moving by a composite is moving twice. -/
theorem comp_move (d' d : DiskFamily r l) (σ : TangSimplex r e n kk l) :
    (d'.comp d).move σ = d'.move (d.move σ) := by
  refine TangSimplex.ext_framing (PBordSimplex.ext rfl ?_) fun s v hv hv' t => ?_
  · ext x
    have h : Total.affinePullback (fun s => ((d'.comp d).disk s).radius)
        (fun s => ((d'.comp d).disk s).centre.ofLp) x =
        Total.affinePullback (fun s => (d.disk s).radius) (fun s => (d.disk s).centre.ofLp)
          (Total.affinePullback (fun s => (d'.disk s).radius)
            (fun s => (d'.disk s).centre.ofLp) x) := by
      refine Prod.ext (funext fun i => ?_) rfl
      simp [Total.affinePullback, DiskFamily.comp, Operad.LittleDisk.comp]
      field_simp [(d.disk x.2.2).radius_pos.ne', (d'.disk x.2.2).radius_pos.ne']
      ring
    change _ ∈ σ.M ↔ _ ∈ σ.M
    rw [h]
  · have h0 : affinePullbackVec ((d'.comp d).disk s).radius
        ((d'.comp d).disk s).radius_pos.ne' ((d'.comp d).disk s).centre.ofLp v =
        affinePullbackVec (d.disk s).radius (d.disk s).radius_pos.ne' (d.disk s).centre.ofLp
          (affinePullbackVec (d'.disk s).radius (d'.disk s).radius_pos.ne'
            (d'.disk s).centre.ofLp v) := by
      ext i
      rcases i with i | j
      · simp [DiskFamily.comp, Operad.LittleDisk.comp]
        field_simp [(d.disk s).radius_pos.ne', (d'.disk s).radius_pos.ne']
        ring
      · simp
    change RealGrassmannian.mapEquiv _ ((σ.framing s).toFun
      ⟨affinePullbackVec ((d'.comp d).disk s).radius _ _ v, _⟩ t) =
      RealGrassmannian.mapEquiv _ (RealGrassmannian.mapEquiv _
        ((σ.framing s).toFun ⟨affinePullbackVec (d.disk s).radius _ _ _, _⟩ t))
    rw [RealGrassmannian.mapEquiv_mapEquiv _ _
      (scaleV r (e + n) ((d'.comp d).disk s).radius⁻¹
        (inv_ne_zero ((d'.comp d).disk s).radius_pos.ne')) fun z => by
          ext i
          rcases i with i | j
          · simp [DiskFamily.comp, Operad.LittleDisk.comp]
            ring
          · simp]
    exact congrArg _ (σ.framing_congr_point s h0 _ _ t)

/-- Moving commutes with the spatial structure maps. -/
theorem move_spatial (φ : Fin (m + 1) → Fin (l + 1)) (d : DiskFamily r l)
    (σ : TangSimplex r e n kk l) : (d.restrict φ).move (σ.spatial φ) = (d.move σ).spatial φ :=
  TangSimplex.ext_framing (PBordSimplex.ext rfl rfl) fun _ _ _ _ _ => rfl

/-- Moving commutes with the selection of intervals. -/
theorem move_reindex (g : ∀ i : Fin (e + n), Fin (kk' i + 1) →o Fin (kk i + 1))
    (d : DiskFamily r l) (σ : TangSimplex r e n kk l) :
    d.move (σ.reindex g) = (d.move σ).reindex g :=
  TangSimplex.ext_framing (PBordSimplex.ext rfl rfl) fun _ _ _ _ _ => rfl

/-- Moving respects parts. -/
theorem move_isPart (d : DiskFamily r l) {σ ρ : TangSimplex r e n kk l} (h : σ.IsPart ρ) :
    (d.move σ).IsPart (d.move ρ) :=
  ⟨fun _ hx => h.1 hx, fun s v hv hv' t =>
    congrArg (RealGrassmannian.mapEquiv
        (scaleV r (e + n) (d.disk s).radius⁻¹ (inv_ne_zero (d.disk s).radius_pos.ne')))
      (h.2 s (affinePullbackVec (d.disk s).radius (d.disk s).radius_pos.ne'
        (d.disk s).centre.ofLp v)
          ((fibre_affinePullback (fun s => (d.disk s).radius)
            (fun s => (d.disk s).radius_pos.ne') (fun s => (d.disk s).centre.ofLp) σ.M s).subset hv)
          ((fibre_affinePullback (fun s => (d.disk s).radius)
            (fun s => (d.disk s).radius_pos.ne') (fun s => (d.disk s).centre.ofLp) ρ.M s).subset hv')
          t)⟩

/-- A tangle in the disk is moved into the image of the disk. -/
theorem mem_ball_of_mem_move (d : DiskFamily r l) {σ : TangSimplex r e n kk l} (hσ : σ.InDisk)
    {x : Total r (e + n) l} (hx : x ∈ (d.move σ).M) :
    WithLp.toLp 2 x.1 ∈ Metric.ball (d.disk x.2.2).centre (d.disk x.2.2).radius := by
  have h := hσ _ (show Total.affinePullback _ _ x ∈ σ.M from hx)
  rw [mem_ball_zero_iff] at h
  have h1 : WithLp.toLp 2 x.1 - (d.disk x.2.2).centre = (d.disk x.2.2).radius •
      WithLp.toLp 2 ((d.disk x.2.2).radius⁻¹ • (x.1 - (d.disk x.2.2).centre.ofLp)) := by
    ext i
    simp [(d.disk x.2.2).radius_pos.ne']
  rw [mem_ball_iff_norm, h1, norm_smul, Real.norm_of_nonneg (d.disk x.2.2).radius_pos.le]
  exact mul_lt_of_lt_one_right (d.disk x.2.2).radius_pos h

end DiskFamily

/-- An `l`-simplex of operators from `m` inputs to `p` outputs of the little `r`-disks operad: a
partial map of the index sets with a family of rectilinear embeddings at each input in its
domain, such that the inputs over one output have pairwise disjoint open images at every
parameter. -/
def DiskOperator (r l m p : ℕ) : Type :=
  {part : Fin m → Option (Fin p × DiskFamily r l) //
    ∀ i i' j d d', part i = some (j, d) → part i' = some (j, d') → i ≠ i' →
      ∀ s, (d.disk s).Apart (d'.disk s)}

namespace DiskOperator

/-- The output and the embedding of an input; `none` for an input outside the domain. -/
abbrev part {r l m p : ℕ} (f : DiskOperator r l m p) : Fin m → Option (Fin p × DiskFamily r l) :=
  f.1

/-- Two inputs with the same output are apart at every parameter. -/
theorem apart {r l m p : ℕ} (f : DiskOperator r l m p) :
    ∀ i i' j d d', f.part i = some (j, d) → f.part i' = some (j, d') → i ≠ i' →
      ∀ s, (d.disk s).Apart (d'.disk s) :=
  f.2

/-- Two operators with the same parts are equal. -/
@[ext]
theorem ext {r l m p : ℕ} {f g : DiskOperator r l m p} (h : f.part = g.part) : f = g :=
  Subtype.ext h

variable {r l l' m m' p q : ℕ}

/-- The identity operator. -/
protected noncomputable def id (r l m : ℕ) : DiskOperator r l m m :=
  ⟨fun i => some (i, DiskFamily.id r l), fun i i' j d d' h h' hne => by
    simp only [Option.some.injEq, Prod.mk.injEq] at h h'
    exact absurd (h.1.trans h'.1.symm) hne⟩

/-- The part of a composite at each input. -/
noncomputable def compPart (f : DiskOperator r l m p) (g : DiskOperator r l p q) (i : Fin m) :
    Option (Fin q × DiskFamily r l) :=
  (f.part i).bind fun x => (g.part x.1).map fun y => (y.1, y.2.comp x.2)

/-- The parts of a composite come from parts of the two operators. -/
theorem compPart_eq_some_iff (f : DiskOperator r l m p) (g : DiskOperator r l p q) (i : Fin m)
    (o : Fin q) (D : DiskFamily r l) :
    compPart f g i = some (o, D) ↔ ∃ j d d', f.part i = some (j, d) ∧
      g.part j = some (o, d') ∧ D = d'.comp d := by
  simp only [compPart, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists,
    Prod.mk.injEq]
  constructor
  · rintro ⟨j, d, h, o', d', h', rfl, rfl⟩
    exact ⟨j, d, d', h, h', rfl⟩
  · rintro ⟨j, d, d', h, h', rfl⟩
    exact ⟨j, d, h, o, d', h', rfl, rfl⟩

/-- Two inputs of a composite with the same output are apart. -/
theorem compPart_apart (f : DiskOperator r l m p) (g : DiskOperator r l p q) :
    ∀ i i' o D D', compPart f g i = some (o, D) → compPart f g i' = some (o, D') → i ≠ i' →
      ∀ s, (D.disk s).Apart (D'.disk s) := by
  intro i i' o D D' h h' hne s
  obtain ⟨j, d, a, hd, ha, rfl⟩ := (compPart_eq_some_iff f g i o D).1 h
  obtain ⟨j', d', a', hd', ha', rfl⟩ := (compPart_eq_some_iff f g i' o D').1 h'
  have hsub : ∀ A B : Operad.LittleDisk (EuclideanSpace ℝ (Fin r)),
      Metric.ball (A.comp B).centre (A.comp B).radius ⊆ Metric.ball A.centre A.radius := by
    intro A B
    refine Metric.ball_subset_ball' ?_
    change A.radius * B.radius + dist (A.radius • B.centre + A.centre) A.centre ≤ A.radius
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg A.radius_pos.le,
      ← mul_add]
    exact mul_le_of_le_one_right A.radius_pos.le B.radius_add_norm_le
  by_cases hj : j = j'
  · subst hj
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans ha'))
    have hap := f.apart i i' j d d' hd hd' hne s
    rw [Operad.LittleDisk.apart_iff] at hap ⊢
    change (a.disk s).radius * (d.disk s).radius + (a.disk s).radius * (d'.disk s).radius ≤
      ‖(a.disk s).radius • (d.disk s).centre + (a.disk s).centre -
        ((a.disk s).radius • (d'.disk s).centre + (a.disk s).centre)‖
    rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (a.disk s).radius_pos.le, ← mul_add]
    exact mul_le_mul_of_nonneg_left hap (a.disk s).radius_pos.le
  · exact (g.apart j j' o a a' ha ha' hj s).mono (hsub _ _) (hsub _ _)

/-- The composite: the partial maps compose, and so do the embeddings along them. -/
noncomputable def comp (f : DiskOperator r l m p) (g : DiskOperator r l p q) :
    DiskOperator r l m q :=
  ⟨compPart f g, compPart_apart f g⟩

/-- The operator pulled back along a map of vertex sets. -/
def restrict (φ : Fin (l' + 1) → Fin (l + 1)) (f : DiskOperator r l m p) :
    DiskOperator r l' m p :=
  ⟨fun i => (f.part i).map fun x => (x.1, x.2.restrict φ), fun i i' j d d' h h' hne s => by
    simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h h'
    obtain ⟨_, a, ha, rfl, rfl⟩ := h
    obtain ⟨_, a', ha', rfl, rfl⟩ := h'
    exact f.apart i i' _ a a' ha ha' hne _⟩

/-- Composition with the identity on the left. -/
theorem id_comp (f : DiskOperator r l m p) : (DiskOperator.id r l m).comp f = f := by
  refine DiskOperator.ext (funext fun i => ?_)
  change ((f.part i).map fun y => (y.1, y.2.comp (DiskFamily.id r l))) = f.part i
  rcases f.part i with _ | ⟨j, d⟩
  · rfl
  · refine congrArg (fun z => some (j, z)) (DiskFamily.ext (funext fun s => ?_))
    ext <;> simp [DiskFamily.comp, DiskFamily.id, Operad.LittleDisk.comp]

/-- Composition with the identity on the right. -/
theorem comp_id (f : DiskOperator r l m p) : f.comp (DiskOperator.id r l p) = f := by
  refine DiskOperator.ext (funext fun i => ?_)
  change ((f.part i).bind fun x => some (x.1, (DiskFamily.id r l).comp x.2)) = f.part i
  rcases f.part i with _ | ⟨j, d⟩
  · rfl
  · refine congrArg (fun z => some (j, z)) (DiskFamily.ext (funext fun s => ?_))
    ext <;> simp [DiskFamily.comp, DiskFamily.id, Operad.LittleDisk.comp]

/-- Composition of operators is associative. -/
theorem comp_assoc {o : ℕ} (f : DiskOperator r l m p) (g : DiskOperator r l p q)
    (h : DiskOperator r l q o) : (f.comp g).comp h = f.comp (g.comp h) := by
  refine DiskOperator.ext (funext fun i => ?_)
  simp only [comp, part, compPart]
  rcases f.1 i with _ | ⟨j, d⟩
  · rfl
  · change (((g.1 j).map _).bind _) = ((g.1 j).bind _).map _
    rcases g.1 j with _ | ⟨j', d'⟩
    · rfl
    · change (h.1 j').map _ = ((h.1 j').map _).map _
      rcases h.1 j' with _ | ⟨j'', d''⟩
      · rfl
      · refine congrArg (fun z => some (j'', z)) (DiskFamily.ext (funext fun s => ?_))
        ext <;> simp [DiskFamily.comp, Operad.LittleDisk.comp, mul_assoc, smul_smul, add_assoc]

/-- Pulling back along the identity changes nothing. -/
theorem restrict_id (f : DiskOperator r l m p) : f.restrict id = f := by
  refine DiskOperator.ext (funext fun i => ?_)
  change (f.part i).map _ = f.part i
  rcases f.part i with _ | ⟨j, d⟩
  · rfl
  · exact congrArg (fun z => some (j, z))
      (DiskFamily.ext (funext fun s => congrArg d.disk (ExtSimplex.map_id s)))

/-- Pulling back along a composite is pulling back twice. -/
theorem restrict_comp {l'' : ℕ} (φ : Fin (l'' + 1) → Fin (l' + 1))
    (ψ : Fin (l' + 1) → Fin (l + 1)) (f : DiskOperator r l m p) :
    f.restrict (ψ ∘ φ) = (f.restrict ψ).restrict φ := by
  refine DiskOperator.ext (funext fun i => ?_)
  change (f.part i).map _ = ((f.part i).map _).map _
  rcases f.part i with _ | ⟨j, d⟩
  · rfl
  · exact congrArg (fun z => some (j, z))
      (DiskFamily.ext (funext fun s => congrArg d.disk (ExtSimplex.map_comp φ ψ s)))

/-- Pulling back respects composition. -/
theorem restrict_comp_comp (φ : Fin (l' + 1) → Fin (l + 1)) (f : DiskOperator r l m p)
    (g : DiskOperator r l p q) : (f.comp g).restrict φ = (f.restrict φ).comp (g.restrict φ) := by
  refine DiskOperator.ext (funext fun i => ?_)
  simp only [comp, part, compPart, restrict]
  rcases f.1 i with _ | ⟨j, d⟩
  · rfl
  · change ((g.1 j).map _).map _ = ((g.1 j).map _).map _
    rcases g.1 j with _ | ⟨j', d'⟩ <;> rfl

/-- Pulling back respects identities. -/
theorem restrict_id_operator (φ : Fin (l' + 1) → Fin (l + 1)) (m : ℕ) :
    (DiskOperator.id r l m).restrict φ = DiskOperator.id r l' m :=
  rfl

end DiskOperator

/-- The objects of the category of operators of the little `r`-disks: a simplicial degree and
a number of inputs. -/
def DiskOperators (_r : ℕ) : Type :=
  SimplexCategory × ℕ

namespace DiskOperators

variable {r : ℕ}

/-- A morphism changes the simplicial degree and applies an operator in the new degree. -/
def Hom (a b : DiskOperators r) : Type :=
  (b.1 ⟶ a.1) × DiskOperator r b.1.len a.2 b.2

/-- Morphisms with the same change of degree and the same operator are equal. -/
theorem Hom.ext {a b : DiskOperators r} {f g : Hom a b} (h : f.1 = g.1)
    (h' : f.2 = g.2) : f = g :=
  Prod.ext h h'

noncomputable instance : Category (DiskOperators r) where
  Hom := Hom
  id a := ⟨𝟙 a.1, DiskOperator.id r a.1.len a.2⟩
  comp {a b c} (f : Hom a b) (g : Hom b c) := ⟨g.1 ≫ f.1, (f.2.restrict g.1.toOrderHom).comp g.2⟩
  id_comp {a b} (f : Hom a b) := Hom.ext (Category.comp_id _) (DiskOperator.id_comp f.2)
  comp_id {a b} (f : Hom a b) := Hom.ext (Category.id_comp _)
    ((congrArg (fun z : DiskOperator r b.1.len a.2 b.2 => z.comp _)
      (DiskOperator.restrict_id f.2)).trans
      (DiskOperator.comp_id f.2))
  assoc {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d) := Hom.ext (Category.assoc _ _ _).symm
    (by
    change (((f.2.restrict _).comp g.2).restrict _).comp h.2 =
      (f.2.restrict (g.1.toOrderHom ∘ h.1.toOrderHom)).comp ((g.2.restrict _).comp h.2)
    rw [DiskOperator.restrict_comp_comp, DiskOperator.comp_assoc, DiskOperator.restrict_comp])

/-- The simplicial degrees over a fixed index set `m`, with the operators that change the degree
alone: along this functor a functor on the category of operators gives its simplicial set at
`m`. -/
noncomputable def degrees (r m : ℕ) : SimplexCategoryᵒᵖ ⥤ DiskOperators r where
  obj L := ⟨L.unop, m⟩
  map φ := (⟨φ.unop, DiskOperator.id r _ m⟩ : Hom (r := r) ⟨_, m⟩ ⟨_, m⟩)
  map_comp _ _ := Hom.ext rfl (DiskOperator.id_comp _).symm

end DiskOperators

/-- An `m`-tuple of `l`-simplices of framed `k`-dimensional tangles over the open unit disk of
`ℝ^r`, all with the same intervals. -/
def DiskTuple (r k : ℕ) (kk : Fin (0 + k) → ℕ) (l m : ℕ) : Type :=
  {p : (∀ i, IntSimplex (kk i) l) × (Fin m → TangSimplex r 0 k kk l) //
    (∀ i, (p.2 i).I = p.1) ∧ ∀ i, (p.2 i).InDisk}

namespace DiskTuple

/-- The common intervals. -/
abbrev I {r k l m : ℕ} {kk : Fin (0 + k) → ℕ} (T : DiskTuple r k kk l m) :
    ∀ i, IntSimplex (kk i) l :=
  T.1.1

/-- The tangles. -/
abbrev tangle {r k l m : ℕ} {kk : Fin (0 + k) → ℕ} (T : DiskTuple r k kk l m) :
    Fin m → TangSimplex r 0 k kk l :=
  T.1.2

/-- They have the common intervals. -/
theorem I_eq {r k l m : ℕ} {kk : Fin (0 + k) → ℕ} (T : DiskTuple r k kk l m) :
    ∀ i, (T.tangle i).I = T.I :=
  T.2.1

/-- They lie over the disk. -/
theorem inDisk {r k l m : ℕ} {kk : Fin (0 + k) → ℕ} (T : DiskTuple r k kk l m) :
    ∀ i, (T.tangle i).InDisk :=
  T.2.2

/-- Tuples with the same intervals and the same tangles are equal. -/
@[ext]
theorem ext {r k l m : ℕ} {kk : Fin (0 + k) → ℕ} {T T' : DiskTuple r k kk l m} (h : T.I = T'.I)
    (h' : T.tangle = T'.tangle) : T = T' :=
  Subtype.ext (Prod.ext h h')

variable {r k l l' l'' m p q : ℕ} {kk kk' kk'' : Fin (0 + k) → ℕ}

/-- The tuple pulled back along a map of vertex sets. -/
noncomputable def spatial (φ : Fin (l' + 1) → Fin (l + 1)) (T : DiskTuple r k kk l m) :
    DiskTuple r k kk l' m :=
  ⟨(fun i => (T.I i).spatial φ, fun i => (T.tangle i).spatial φ),
    fun i => funext fun a => congrArg (fun z : IntSimplex (kk a) l => z.spatial φ)
      (congrFun (T.I_eq i) a),
    fun i x hx => T.inDisk i (Total.map φ x) hx⟩

/-- The tuple with intervals selected by monotone maps. -/
noncomputable def reindex (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1))
    (T : DiskTuple r k kk l m) : DiskTuple r k kk' l m :=
  ⟨(fun i => (T.I i).reindex (g i), fun i => (T.tangle i).reindex g),
    fun i => funext fun a => congrArg (fun z : IntSimplex (kk a) l => z.reindex (g a))
      (congrFun (T.I_eq i) a),
    fun i x hx => T.inDisk i x hx.1⟩

/-- The piece contributed to the output `j` by the input `i`. -/
noncomputable def piece (f : DiskOperator r l m p) (T : DiskTuple r k kk l m) (j : Fin p)
    (i : Fin m) : TangSimplex r 0 k kk l :=
  (f.part i).elim (TangSimplex.empty r T.I) fun x =>
    if x.1 = j then x.2.move (T.tangle i) else TangSimplex.empty r T.I

/-- The intervals of a piece are the common ones. -/
theorem piece_I (f : DiskOperator r l m p) (T : DiskTuple r k kk l m) (j : Fin p) (i : Fin m) :
    (piece f T j i).I = T.I := by
  unfold piece
  rcases f.part i with _ | ⟨j', d⟩
  · rfl
  · simp only [Option.elim]
    split
    · exact T.I_eq i
    · rfl

/-- A piece is the moved tangle when the input goes to the output in question. -/
theorem piece_eq (f : DiskOperator r l m p) (T : DiskTuple r k kk l m) {j : Fin p} {i : Fin m}
    {d : DiskFamily r l} (h : f.part i = some (j, d)) : piece f T j i = d.move (T.tangle i) := by
  simp [piece, h]

/-- The points of a piece. -/
theorem mem_piece_iff (f : DiskOperator r l m p) (T : DiskTuple r k kk l m) (j : Fin p)
    (i : Fin m) (x : Total r (0 + k) l) :
    x ∈ (piece f T j i).M ↔ ∃ d, f.part i = some (j, d) ∧ x ∈ (d.move (T.tangle i)).M := by
  unfold piece
  rcases f.part i with _ | ⟨j', d⟩
  · simp [TangSimplex.empty]
  · simp only [Option.elim]
    split_ifs with h
    · subst h
      exact ⟨fun hx => ⟨d, rfl, hx⟩, fun ⟨_, h', hx⟩ =>
        (Prod.mk.inj (Option.some.inj h')).2 ▸ hx⟩
    · exact ⟨False.elim, fun ⟨_, h', _⟩ => absurd (Prod.mk.inj (Option.some.inj h')).1 h⟩

/-- The pieces at one output are disjoint, so they have exactly one union. -/
theorem existsUnique_operate (f : DiskOperator r l m p) (T : DiskTuple r k kk l m) (j : Fin p) :
    ∃! ρ : TangSimplex r 0 k kk l, ρ.I = T.I ∧ ρ.M = ⋃ i, (piece f T j i).M ∧
      ∀ i s v (hv : v ∈ fibre (piece f T j i).M s) (hv' : v ∈ fibre ρ.M s) t,
        (ρ.framing s).toFun ⟨v, hv'⟩ t = ((piece f T j i).framing s).toFun ⟨v, hv⟩ t :=
  TangSimplex.existsUnique_iUnion T.I (piece f T j) (piece_I f T j) fun i i' hne =>
    Set.disjoint_left.2 fun x hx hx' => by
      obtain ⟨d, hd, hxd⟩ := (mem_piece_iff f T j i x).1 hx
      obtain ⟨d', hd', hxd'⟩ := (mem_piece_iff f T j i' x).1 hx'
      exact Set.disjoint_left.1 (f.apart i i' j d d' hd hd' hne x.2.2)
        (d.mem_ball_of_mem_move (T.inDisk i) hxd) (d'.mem_ball_of_mem_move (T.inDisk i') hxd')

/-- The output `j` of an operator: the union of the pieces, framed as each of them. -/
noncomputable def operateAt (f : DiskOperator r l m p) (T : DiskTuple r k kk l m) (j : Fin p) :
    TangSimplex r 0 k kk l :=
  (existsUnique_operate f T j).choose

/-- The intervals of an output are the common ones. -/
theorem operateAt_I (f : DiskOperator r l m p) (T : DiskTuple r k kk l m) (j : Fin p) :
    (operateAt f T j).I = T.I :=
  (existsUnique_operate f T j).choose_spec.1.1

/-- The points of an output. -/
theorem mem_operateAt_iff (f : DiskOperator r l m p) (T : DiskTuple r k kk l m) (j : Fin p)
    (x : Total r (0 + k) l) :
    x ∈ (operateAt f T j).M ↔
      ∃ i d, f.part i = some (j, d) ∧ x ∈ (d.move (T.tangle i)).M := by
  rw [operateAt, (existsUnique_operate f T j).choose_spec.1.2.1, Set.mem_iUnion]
  exact exists_congr fun i => mem_piece_iff f T j i x

/-- The result of applying an operator to a tuple: the inputs over each output are moved by
their embeddings and united. -/
noncomputable def operate (f : DiskOperator r l m p) (T : DiskTuple r k kk l m) :
    DiskTuple r k kk l p :=
  ⟨(T.I, operateAt f T), operateAt_I f T, fun j x hx => by
    obtain ⟨i, d, -, hxd⟩ := (mem_operateAt_iff f T j x).1 hx
    refine Metric.ball_subset_ball' ?_ (d.mem_ball_of_mem_move (T.inDisk i) hxd)
    rw [dist_zero_right]
    exact (d.disk x.2.2).radius_add_norm_le⟩

/-- Each moved input is a part of its output. -/
theorem isPart_operateAt (f : DiskOperator r l m p) (T : DiskTuple r k kk l m) {j : Fin p}
    {i : Fin m} {d : DiskFamily r l} (h : f.part i = some (j, d)) :
    (d.move (T.tangle i)).IsPart (operateAt f T j) := by
  refine ⟨fun x hx => (mem_operateAt_iff f T j x).2 ⟨i, d, h, hx⟩, fun s v hv hv' t => ?_⟩
  have hv'' : v ∈ fibre (piece f T j i).M s := by rw [piece_eq f T h]; exact hv
  exact ((existsUnique_operate f T j).choose_spec.1.2.2 i s v hv'' hv' t).trans
    (TangSimplex.framing_congr_simplex (piece_eq f T h) s v hv'' hv t)

/-- A simplex with the common intervals, the points of an output, and each moved input as a part
is that output. -/
theorem eq_operateAt (f : DiskOperator r l m p) (T : DiskTuple r k kk l m) (j : Fin p)
    {ρ : TangSimplex r 0 k kk l} (hI : ρ.I = T.I)
    (hM : ∀ x, x ∈ ρ.M ↔ ∃ i d, f.part i = some (j, d) ∧ x ∈ (d.move (T.tangle i)).M)
    (hF : ∀ i d, f.part i = some (j, d) → (d.move (T.tangle i)).IsPart ρ) :
    ρ = operateAt f T j := by
  refine TangSimplex.ext_framing (PBordSimplex.ext (hI.trans (operateAt_I f T j).symm)
    (Set.ext fun x => (hM x).trans (mem_operateAt_iff f T j x).symm)) fun s v hv hv' t => ?_
  obtain ⟨i, d, h, hx⟩ := (hM _).1 hv
  exact ((hF i d h).2 s v hx hv t).trans ((isPart_operateAt f T h).2 s v hx hv' t).symm

/-- The identity operator changes nothing. -/
theorem operate_id (T : DiskTuple r k kk l m) : operate (DiskOperator.id r l m) T = T := by
  refine DiskTuple.ext rfl (funext fun j => ?_)
  refine (eq_operateAt _ T j (T.I_eq j) (fun x => ?_) fun i d h => ?_).symm
  · constructor
    · exact fun hx => ⟨j, DiskFamily.id r l, rfl, by rwa [DiskFamily.id_move]⟩
    · rintro ⟨i, d, h, hx⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rwa [DiskFamily.id_move] at hx
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [DiskFamily.id_move]
    exact ⟨subset_rfl, fun _ _ _ _ _ => rfl⟩

/-- A composite operator acts as the two operators in turn. -/
theorem operate_comp (f : DiskOperator r l m p) (g : DiskOperator r l p q)
    (T : DiskTuple r k kk l m) : operate (f.comp g) T = operate g (operate f T) := by
  refine DiskTuple.ext rfl (funext fun o => ?_)
  refine (eq_operateAt (f.comp g) T o (operateAt_I g _ o) (fun x => ?_) fun i D h => ?_).symm
  · constructor
    · intro hx
      obtain ⟨j, d', hg, hxj⟩ := (mem_operateAt_iff g _ o x).1 hx
      obtain ⟨i, d, hf, hxi⟩ := (mem_operateAt_iff f T j _).1 hxj
      refine ⟨i, d'.comp d, (DiskOperator.compPart_eq_some_iff f g i o _).2
        ⟨j, d, d', hf, hg, rfl⟩, ?_⟩
      rw [DiskFamily.comp_move]
      exact hxi
    · rintro ⟨i, D, h, hx⟩
      obtain ⟨j, d, d', hf, hg, rfl⟩ := (DiskOperator.compPart_eq_some_iff f g i o D).1 h
      rw [DiskFamily.comp_move] at hx
      exact (mem_operateAt_iff g _ o x).2
        ⟨j, d', hg, (d'.move_isPart (isPart_operateAt f T hf)).1 hx⟩
  · obtain ⟨j, d, d', hf, hg, rfl⟩ := (DiskOperator.compPart_eq_some_iff f g i o D).1 h
    rw [DiskFamily.comp_move]
    have h1 := d'.move_isPart (isPart_operateAt f T hf)
    have h2 := isPart_operateAt g (operate f T) hg
    exact ⟨h1.1.trans h2.1, fun s v hv hv' t =>
      (h2.2 s v (h1.1 hv) hv' t).trans (h1.2 s v hv (h1.1 hv) t)⟩

/-- Operators commute with the spatial structure maps. -/
theorem spatial_operate (φ : Fin (l' + 1) → Fin (l + 1)) (f : DiskOperator r l m p)
    (T : DiskTuple r k kk l m) :
    (operate f T).spatial φ = operate (f.restrict φ) (T.spatial φ) := by
  refine DiskTuple.ext rfl (funext fun j => ?_)
  refine eq_operateAt _ _ j (((operate f T).spatial φ).I_eq j) (fun x => ?_) fun i D h => ?_
  · constructor
    · intro hx
      obtain ⟨i, d, h, hxd⟩ := (mem_operateAt_iff f T j _).1 hx
      exact ⟨i, d.restrict φ, (congrArg (Option.map _) h).trans (Option.map_some ..), hxd⟩
    · rintro ⟨i, D, h, hx⟩
      obtain ⟨⟨_, d⟩, hd, hD⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hD
      exact (mem_operateAt_iff f T _ _).2 ⟨i, d, hd, hx⟩
  · obtain ⟨⟨_, d⟩, hd, hD⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hD
    have h1 := isPart_operateAt f T hd
    exact ⟨fun x hx => h1.1 hx, fun s v hv hv' t => h1.2 (ExtSimplex.map φ s) v hv hv' t⟩

/-- Operators commute with the selection of intervals. -/
theorem reindex_operate (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1))
    (f : DiskOperator r l m p) (T : DiskTuple r k kk l m) :
    (operate f T).reindex g = operate f (T.reindex g) := by
  refine DiskTuple.ext rfl (funext fun j => ?_)
  refine eq_operateAt _ _ j (((operate f T).reindex g).I_eq j) (fun x => ?_) fun i d h => ?_
  · constructor
    · intro hx
      obtain ⟨i, d, h, hxd⟩ := (mem_operateAt_iff f T j x).1 hx.1
      refine ⟨i, d, h, ?_⟩
      change x ∈ (d.move ((T.tangle i).reindex g)).M
      rw [DiskFamily.move_reindex]
      refine ⟨hxd, ?_⟩
      change x.2 ∈ boxFamily fun a => ((T.tangle i).I a).reindex (g a)
      rw [T.I_eq i, ← operateAt_I f T j]
      exact hx.2
    · rintro ⟨i, d, h, hx⟩
      change x ∈ (d.move ((T.tangle i).reindex g)).M at hx
      rw [DiskFamily.move_reindex] at hx
      refine ⟨(mem_operateAt_iff f T j x).2 ⟨i, d, h, hx.1⟩, ?_⟩
      change x.2 ∈ boxFamily fun a => ((operateAt f T j).I a).reindex (g a)
      rw [operateAt_I, ← T.I_eq i]
      exact hx.2
  · have h1 := isPart_operateAt f T h
    change (d.move ((T.tangle i).reindex g)).IsPart _
    rw [DiskFamily.move_reindex]
    refine ⟨fun x hx => ⟨h1.1 hx.1, ?_⟩, fun s v hv hv' t => h1.2 s v hv.1 hv'.1 t⟩
    change x.2 ∈ boxFamily fun a => ((operateAt f T j).I a).reindex (g a)
    rw [operateAt_I, ← T.I_eq i]
    exact hx.2

/-- Pulling back along the identity changes nothing. -/
theorem spatial_id (T : DiskTuple r k kk l m) : T.spatial id = T :=
  DiskTuple.ext (funext fun i => IntSimplex.spatial_id (T.I i))
    (funext fun i => TangSimplex.spatial_id (T.tangle i))

/-- Pulling back along a composite is pulling back twice. -/
theorem spatial_comp (φ : Fin (l'' + 1) → Fin (l' + 1)) (ψ : Fin (l' + 1) → Fin (l + 1))
    (T : DiskTuple r k kk l m) : T.spatial (ψ ∘ φ) = (T.spatial ψ).spatial φ :=
  DiskTuple.ext (funext fun i => IntSimplex.spatial_comp φ ψ (T.I i))
    (funext fun i => TangSimplex.spatial_comp φ ψ (T.tangle i))

/-- The spatial structure maps commute with the selection of intervals. -/
theorem spatial_reindex (φ : Fin (l' + 1) → Fin (l + 1))
    (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1)) (T : DiskTuple r k kk l m) :
    (T.reindex g).spatial φ = (T.spatial φ).reindex g :=
  DiskTuple.ext rfl (funext fun i => TangSimplex.spatial_reindex φ g (T.tangle i))

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (T : DiskTuple r k kk l m) : T.reindex (fun _ => OrderHom.id) = T :=
  DiskTuple.ext rfl (funext fun i => TangSimplex.reindex_id (T.tangle i))

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1))
    (h : ∀ i, Fin (kk'' i + 1) →o Fin (kk' i + 1)) (T : DiskTuple r k kk l m) :
    (T.reindex g).reindex h = T.reindex fun i => (g i).comp (h i) :=
  DiskTuple.ext rfl (funext fun i => TangSimplex.reindex_comp g h (T.tangle i))

end DiskTuple

/-- The action of the little `r`-disks operad on the framed `k`-dimensional tangles in the open
unit disk `D` of `ℝ^r`, so that for `r = n - k` it is the `E_(n-k)`-monoidal structure of
`Tang_(k,n)`.  It is a functor on the category of operators with values in `k`-uple simplicial
sets, the simplicial degree of the space being part of the object.  At `(l, m)` its level `K`
consists of the `m`-tuples of `l`-simplices of `Tang r 0 k` at `K` lying over `D` with common
intervals.  An operator pulls the tuple back to the new degree, carries the tangle at each input
in its domain along the rectilinear embedding of that input, with its framing, forgets the
others, and takes the disjoint union over each output.

See more: lurie-classification-tft-cobordism-hypothesis p.106
See more: lurie-classification-tft-cobordism-hypothesis p.88
See more: lurie-classification-tft-cobordism-hypothesis p.105
See more: lurie-classification-tft-cobordism-hypothesis p.106
Convention: an E_r-algebra in Cat_(∞,k) with Cartesian product is a simplicially enriched functor on the category of operators (HA 2.4.2), here written on its category of elements over Δ; tuples share their intervals as in Calaque–Scheimbauer's disjoint union, the spaces of intervals being contractible; simplices of configurations are smooth, radii at most one, and tangles are not completed. -/
noncomputable def littleDisksTang (r k : ℕ) :
    DiskOperators r ⥤ (Fin (0 + k) → SimplexCategory)ᵒᵖ ⥤ Type where
  obj a :=
    { obj := fun K => DiskTuple r k (fun i => (K.unop i).len) a.1.len a.2
      map := fun g => TypeCat.ofHom (DiskTuple.reindex fun i => (g.unop i).toOrderHom)
      map_id := fun K => by
        ext T : 3
        exact DiskTuple.reindex_id T
      map_comp := fun g h => by
        ext T : 3
        exact (DiskTuple.reindex_comp (fun i => (g.unop i).toOrderHom)
          (fun i => (h.unop i).toOrderHom) T).symm }
  map {a b} (f : DiskOperators.Hom a b) :=
    { app := fun K => TypeCat.ofHom fun T =>
        DiskTuple.operate f.2 (DiskTuple.spatial f.1.toOrderHom T)
      naturality := fun K K' g => by
        ext T : 3
        exact (congrArg _ (DiskTuple.spatial_reindex _ _ T)).trans
          (DiskTuple.reindex_operate _ f.2 _).symm }
  map_id a := by
    ext K T : 5
    exact (congrArg (DiskTuple.operate _) (DiskTuple.spatial_id T)).trans
      (DiskTuple.operate_id T)
  map_comp {a b c} (f : DiskOperators.Hom a b) (g : DiskOperators.Hom b c) := by
    ext K T : 5
    change DiskTuple.operate ((f.2.restrict g.1.toOrderHom).comp g.2)
        (DiskTuple.spatial (f.1.toOrderHom ∘ g.1.toOrderHom) T) =
      DiskTuple.operate g.2 (DiskTuple.spatial g.1.toOrderHom
        (DiskTuple.operate f.2 (DiskTuple.spatial f.1.toOrderHom T)))
    rw [DiskTuple.spatial_operate, DiskTuple.operate_comp, DiskTuple.spatial_comp]

end HigherTangle
