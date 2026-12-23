import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.HeightChange
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.IsotopyClass
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.PictureFamily

/-!
# Diagrams arranged side by side and moved

An arrangement has, for each of finitely many summands, a family of injective immersions of the
surface, and a set of parameters at which the ranges of different summands do not meet. Objects
are arranged at a parameter, diagrams along a path of parameters that stands still near the faces:
the union of their images is a diagram, and its class depends only on the classes of the diagrams
and on the path up to homotopy in the set. Stacking is concatenation, so the motion of vertical
lines along a path commutes with diagrams and the reversed path gives the inverse.

## Main definitions

* `Canon.Arrangement`: families of maps for the summands and the set of allowed parameters.
* `Canon.Arrangement.IsArranged`, `Canon.Arrangement.IsMoved`: arranged objects and diagrams.
* `Canon.Arrangement.move`: the class of the diagrams moved along a path.
* `Canon.Arrangement.moveIso`: the isomorphism given by moving lines.

## Main results

* `Canon.Arrangement.move_homotopic`, `Canon.Arrangement.move_eq_of_convex`.
* `Canon.Arrangement.move_comp`, `Canon.Arrangement.move_natural`.
-/

noncomputable section

open CategoryTheory Set Filter Function
open scoped Manifold ContDiff Topology
open Canon.Skein

namespace Canon

universe u v w

namespace Skein.RibbonPicture

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*}

/-- Pictures taken together. -/
def iUnion (P : ι → RibbonPicture κ Coupon I M) : RibbonPicture κ Coupon I M :=
  (⋃ j, (P j).ribbons, ⋃ j, (P j).coupons)

/-- The points of pictures taken together. -/
lemma points_iUnion (P : ι → RibbonPicture κ Coupon I M) :
    (iUnion P).points = ⋃ j, (P j).points := by
  ext z
  simp only [points, ribbonSet, iUnion, ribbons, coupons, mem_union, mem_image, mem_iUnion]
  constructor
  · rintro (⟨d, ⟨j, hj⟩, e⟩ | ⟨c, ⟨j, hj⟩, hz⟩)
    exacts [⟨j, .inl ⟨d, hj, e⟩⟩, ⟨j, .inr ⟨c, hj, hz⟩⟩]
  · rintro ⟨j, ⟨d, hd, e⟩ | ⟨c, hc, hz⟩⟩
    exacts [.inl ⟨d, ⟨j, hd⟩, e⟩, .inr ⟨c, ⟨j, hc⟩, hz⟩]

/-- The first picture and the others. -/
lemma iUnion_fin_succ {n : ℕ} (P : Fin (n + 1) → RibbonPicture κ Coupon I M) :
    iUnion P = (P 0).union (iUnion fun j : Fin n => P j.succ) := by
  refine Prod.ext ?_ ?_ <;> ext d <;>
    simp only [iUnion, RibbonPicture.union, ribbons, coupons, mem_iUnion, mem_union,
      Fin.exists_fin_succ]

/-- Two pictures taken together are their union. -/
lemma iUnion_two (P : Fin 2 → RibbonPicture κ Coupon I M) : iUnion P = (P 0).union (P 1) := by
  refine Prod.ext ?_ ?_ <;> ext d <;>
    simp [iUnion, RibbonPicture.union, ribbons, coupons, Fin.exists_fin_two]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The image of pictures taken together. -/
lemma map_iUnion (f : M → N) (P : ι → RibbonPicture κ Coupon I M) :
    ((iUnion P).map f : RibbonPicture κ Coupon J N) = iUnion fun j => (P j).map f :=
  Prod.ext (image_iUnion ..) (image_iUnion ..)

/-- Unions of pictures taken together. -/
lemma iUnion_union (P Q : ι → RibbonPicture κ Coupon I M) :
    iUnion (fun j => (P j).union (Q j)) = (iUnion P).union (iUnion Q) :=
  Prod.ext (iUnion_union_distrib _ _) (iUnion_union_distrib _ _)

end Skein.RibbonPicture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} {Coupon : List (TangleEnd V) → List (TangleEnd V) → Type v}

namespace SkeinObject

/-- An object moved by an injective immersion, with the same numbering. -/
@[simps]
def pushforward (f : S → S) (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I I f x))
    (X : SkeinObject V I S) : SkeinObject V I S where
  size := X.size
  point i := tangentMap I I f (X.point i)
  injective_proj := hinj.comp X.injective_proj
  framing_ne_zero i h := X.framing_ne_zero i (himm _ (h.trans (map_zero _).symm))
  colour := X.colour
  upward := X.upward

omit [IsManifold I ∞ S] in
/-- The map carries the object to the moved one. -/
lemma isMovedTo_pushforward (f : S → S) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I I f x)) (X : SkeinObject V I S) :
    IsMovedTo f X (X.pushforward f hinj himm) :=
  ⟨Equiv.refl _, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- Objects without common points, numbered together. -/
def sigma {n : ℕ} (X : Fin n → SkeinObject V I S)
    (h : ∀ j k i l, ((X j).point i).proj = ((X k).point l).proj → j = k) :
    SkeinObject V I S where
  size := Fintype.card (Σ j, Fin (X j).size)
  point m := (X ((Fintype.equivFin (Σ j, Fin (X j).size)).symm m).1).point
    ((Fintype.equivFin (Σ j, Fin (X j).size)).symm m).2
  injective_proj m m' e := by
    refine (Fintype.equivFin (Σ j, Fin (X j).size)).symm.injective ?_
    dsimp only at e
    generalize (Fintype.equivFin (Σ j, Fin (X j).size)).symm m = p,
      (Fintype.equivFin (Σ j, Fin (X j).size)).symm m' = p' at e ⊢
    obtain ⟨j, i⟩ := p
    obtain ⟨k, l⟩ := p'
    obtain rfl := h j k i l e
    exact congrArg (Sigma.mk j) ((X j).injective_proj e)
  framing_ne_zero m := (X _).framing_ne_zero _
  colour m := (X ((Fintype.equivFin (Σ j, Fin (X j).size)).symm m).1).colour
    ((Fintype.equivFin (Σ j, Fin (X j).size)).symm m).2
  upward m := (X ((Fintype.equivFin (Σ j, Fin (X j).size)).symm m).1).upward
    ((Fintype.equivFin (Σ j, Fin (X j).size)).symm m).2

omit [IsManifold I ∞ S] in
/-- The lines over objects numbered together. -/
lemma column_sigma {n : ℕ} (X : Fin n → SkeinObject V I S)
    (h : ∀ j k i l, ((X j).point i).proj = ((X k).point l).proj → j = k) (J : Set ℝ) :
    (sigma X h).column Coupon J = RibbonPicture.iUnion fun j => (X j).column Coupon J := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (iUnion_eq_empty.2 fun _ => rfl).symm
  · rintro ⟨m, t, ht, r, hr, rfl⟩
    exact mem_iUnion.2 ⟨_, _, t, ht, r, hr, rfl⟩
  · intro hd
    obtain ⟨j, i, t, ht, r, hr, rfl⟩ := mem_iUnion.1 hd
    refine ⟨Fintype.equivFin (Σ j, Fin (X j).size) ⟨j, i⟩, t, ht, r, hr, ?_⟩
    show _ = ((⟨(((X _).point _).proj, t), (((X _).point _).2, (0 : ℝ))⟩,
      ⟨(((X _).point _).proj, t), ((0 : E), if (X _).upward _ then r else -r)⟩, (X _).colour _) :
        RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ))
    rw [Equiv.symm_apply_apply]

end SkeinObject

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The points of the objects of a diagram are points of it. -/
lemma SkeinDiagram.objects_mem_points {X Y : SkeinObject V I S} (T : SkeinDiagram X Y) :
    (∀ i, ((X.point i).proj, (0 : ℝ)) ∈ T.picture.points) ∧
      ∀ i, ((Y.point i).proj, (1 : ℝ)) ∈ T.picture.points := by
  obtain ⟨η, hη0, hη1, h⟩ := T.collar
  exact ⟨fun i => .inl ⟨_, ((Set.ext_iff.1 (congrArg Prod.fst h) _).2
      (.inl ⟨i, 0, ⟨le_rfl, hη0.le⟩, 1, one_pos, rfl⟩)).1, rfl⟩,
    fun i => .inl ⟨_, ((Set.ext_iff.1 (congrArg Prod.fst h) _).2
      (.inr ⟨i, 1, ⟨by linarith, le_rfl⟩, 1, one_pos, rfl⟩)).1, rfl⟩⟩

/-- Smooth families that never meet form one between objects with all their points. -/
theorem SkeinDiagram.isPictureFamily_iUnion {n : ℕ} :
    ∀ {X Y : Fin n → SkeinObject V I S} {Z W : SkeinObject V I S}
      {P : Fin n → ℝ → RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ)},
      (∀ j, IsPictureFamily (X j) (Y j) (P j)) →
      (∀ s j k, j ≠ k → Disjoint (P j s).points (P k s).points) →
      (∀ J, Z.column (CouponColour V) J =
        RibbonPicture.iUnion fun j => (X j).column (CouponColour V) J) →
      (∀ J, W.column (CouponColour V) J =
        RibbonPicture.iUnion fun j => (Y j).column (CouponColour V) J) →
      IsPictureFamily Z W fun s => RibbonPicture.iUnion fun j => P j s := by
  induction n with
  | zero =>
    intro X Y Z W P _ _ hZ hW
    have hempty : ∀ J, Z.column (CouponColour V) J = (∅, ∅) := fun J =>
      (hZ J).trans (Prod.ext (iUnion_of_empty _) (iUnion_of_empty _))
    have hempty' : ∀ J, W.column (CouponColour V) J = (∅, ∅) := fun J =>
      (hW J).trans (Prod.ext (iUnion_of_empty _) (iUnion_of_empty _))
    obtain ⟨η, h0, h1, hcol⟩ := (lines Z).collar
    let T : SkeinDiagram Z W := ⟨(lines Z).graph, (lines Z).free_end, η, h0, h1,
      hcol.trans (congrArg _ ((hempty _).trans (hempty' _).symm))⟩
    convert isPictureFamily_const T using 2 with s
    exact ((isVerticalLines_lines Z).trans (hempty _)).trans
      (Prod.ext (iUnion_of_empty _) (iUnion_of_empty _)).symm |>.symm
  | succ n ih =>
    intro X Y Z W P hP hd hZ hW
    have hsep : ∀ j k i l, ((X (Fin.succ j)).point i).proj = ((X (Fin.succ k)).point l).proj →
        j = k := fun j k i l e => by
      by_contra hjk
      obtain ⟨U, hU⟩ := (hP j.succ).exists_diagram 0
      obtain ⟨U', hU'⟩ := (hP k.succ).exists_diagram 0
      have h1 := U.objects_mem_points.1 i
      have h2 := U'.objects_mem_points.1 l
      rw [hU] at h1
      rw [hU', ← e] at h2
      exact disjoint_left.1 (hd 0 _ _ ((Fin.succ_injective _).ne hjk)) h1 h2
    have hsep' : ∀ j k i l, ((Y (Fin.succ j)).point i).proj = ((Y (Fin.succ k)).point l).proj →
        j = k := fun j k i l e => by
      by_contra hjk
      obtain ⟨U, hU⟩ := (hP j.succ).exists_diagram 0
      obtain ⟨U', hU'⟩ := (hP k.succ).exists_diagram 0
      have h1 := U.objects_mem_points.2 i
      have h2 := U'.objects_mem_points.2 l
      rw [hU] at h1
      rw [hU', ← e] at h2
      exact disjoint_left.1 (hd 0 _ _ ((Fin.succ_injective _).ne hjk)) h1 h2
    have h := (hP 0).union (Z := Z) (W := W)
      (ih (fun j => hP j.succ) (fun s j k hjk => hd s _ _ ((Fin.succ_injective _).ne hjk))
        (SkeinObject.column_sigma _ hsep) (SkeinObject.column_sigma _ hsep'))
      (fun J => by rw [hZ, RibbonPicture.iUnion_fin_succ, SkeinObject.column_sigma])
      (fun J => by rw [hW, RibbonPicture.iUnion_fin_succ, SkeinObject.column_sigma])
      fun s => by
        rw [RibbonPicture.points_iUnion]
        exact disjoint_iUnion_right.2 fun j => hd s _ _ (Fin.succ_ne_zero j).symm
    simpa only [RibbonPicture.iUnion_fin_succ] using h

/-- Families of injective immersions of a surface for `n` summands, and parameters at which the
ranges of different summands do not meet. -/
structure Arrangement (I : ModelWithCorners ℝ E H) (S : Type w) [TopologicalSpace S]
    [ChartedSpace H S] (n : ℕ) (Q : Type*) [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  /-- The family of each summand. -/
  motion : Fin n → Q → S → S
  isImmersionFamily : ∀ j, IsImmersionFamily (I := I) (motion j)
  /-- The allowed parameters. -/
  domain : Set Q
  disjoint : ∀ q ∈ domain, ∀ j k, j ≠ k → ∀ x y, motion j q x ≠ motion k q y

namespace Arrangement

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
  (A : Arrangement I S n Q) {a b : ℝ → Q} {q q₀ q₁ q₂ : Q}

/-- A smooth path of allowed parameters that stands still near the faces. -/
structure IsPath (a : ℝ → Q) (q₀ q₁ : Q) : Prop where
  isHeightPath : IsHeightPath a q₀ q₁
  mem : ∀ h, a h ∈ A.domain

/-- The object has the points of the objects moved to their places at the parameter. -/
def IsArranged (q : Q) (X : Fin n → SkeinObject V I S) (Z : SkeinObject V I S) : Prop :=
  ∀ J, Z.column (CouponColour V) J = RibbonPicture.iUnion fun j =>
    ((X j).column (CouponColour V) J).map (heightMap (A.motion j) fun _ => q)

/-- The diagram consists of the diagrams moved along the path. -/
def IsMoved (a : ℝ → Q) {X Y : Fin n → SkeinObject V I S} {Z W : SkeinObject V I S}
    (T : ∀ j, SkeinDiagram (X j) (Y j)) (U : SkeinDiagram Z W) : Prop :=
  U.picture = RibbonPicture.iUnion fun j => (T j).picture.map (heightMap (A.motion j) a)

/-- The moved summand. -/
abbrev moveObject (q : Q) (j : Fin n) (X : SkeinObject V I S) : SkeinObject V I S :=
  X.pushforward (A.motion j q) ((A.isImmersionFamily j).injective q)
    ((A.isImmersionFamily j).immersion q)

variable {A}

omit [IsManifold I ∞ S] in
/-- A constant path. -/
lemma isPath_const (hq : q ∈ A.domain) : A.IsPath (fun _ => q) q q :=
  ⟨isHeightPath_const q, fun _ => hq⟩

omit [IsManifold I ∞ S] in
/-- The first end is allowed. -/
lemma IsPath.mem_left (ha : A.IsPath a q₀ q₁) : q₀ ∈ A.domain := by
  obtain ⟨η, h0, h, -⟩ := ha.isHeightPath.ends
  exact h 0 h0.le ▸ ha.mem 0

omit [IsManifold I ∞ S] in
/-- The last end is allowed. -/
lemma IsPath.mem_right (ha : A.IsPath a q₀ q₁) : q₁ ∈ A.domain := by
  obtain ⟨η, h0, -, h⟩ := ha.isHeightPath.ends
  exact h 1 (by linarith) ▸ ha.mem 1

omit [IsManifold I ∞ S] in
/-- The concatenation of two paths. -/
lemma IsPath.concat (ha : A.IsPath a q₀ q₁) (hb : A.IsPath b q₁ q₂) :
    A.IsPath (pathConcat a b) q₀ q₂ := by
  refine ⟨ha.isHeightPath.concat hb.isHeightPath, fun h => ?_⟩
  obtain ⟨η, h0, -, ha1⟩ := ha.isHeightPath.ends
  obtain ⟨η', h0', hb0, -⟩ := hb.isHeightPath.ends
  rw [pathConcat, hb0 0 h0'.le]
  rcases le_or_gt (2 * h - 1) η' with hh | hh
  · rw [hb0 _ hh, sub_self, add_zero]
    exact ha.mem _
  · rw [ha1 (2 * h) (by linarith), add_sub_cancel]
    exact hb.mem _

/-- Along a homotopy the moved diagrams form a smooth family of pictures. -/
theorem isPictureFamily_moved {G : ℝ → ℝ → Q} (hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 p.2)
    (hp : ∀ s, A.IsPath (G s) q₀ q₁) {X Y : Fin n → SkeinObject V I S} {Z W : SkeinObject V I S}
    (T : ∀ j, SkeinDiagram (X j) (Y j)) (hZ : A.IsArranged q₀ X Z) (hW : A.IsArranged q₁ Y W) :
    SkeinDiagram.IsPictureFamily Z W fun s =>
      RibbonPicture.iUnion fun j => (T j).picture.map (heightMap (A.motion j) (G s)) := by
  refine SkeinDiagram.isPictureFamily_iUnion
    (X := fun j => A.moveObject q₀ j (X j)) (Y := fun j => A.moveObject q₁ j (Y j))
    (fun j => ?_) (fun s j k hjk => ?_) (fun J => ?_) fun J => ?_
  · refine (T j).isPictureFamily_map
      (g := fun s => heightMap (A.motion j) (G s)) ?_
      (fun s => injective_heightMap (A.isImmersionFamily j))
      (fun s => injective_mfderiv_heightMap (A.isImmersionFamily j) (hp s).isHeightPath.smooth)
      (fun s => heightMap_snd) fun s => (hp s).isHeightPath.mapsEnds (A.isImmersionFamily j)
        (SkeinObject.isMovedTo_pushforward ..) (SkeinObject.isMovedTo_pushforward ..)
    exact ((A.isImmersionFamily j).smooth.comp ((hG.contMDiff.comp (contMDiff_fst.prodMk_space
      (contMDiff_snd.comp contMDiff_snd))).prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  · rw [RibbonPicture.points_map, RibbonPicture.points_map, disjoint_left]
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, e⟩
    have h2 : y.2 = x.2 := (congrArg Prod.snd e :)
    have h1 : A.motion k (G s y.2) y.1 = A.motion j (G s x.2) x.1 := (congrArg Prod.fst e :)
    rw [h2] at h1
    exact A.disjoint _ ((hp s).mem x.2) j k hjk _ _ h1.symm
  · exact (hZ J).trans (congrArg RibbonPicture.iUnion (funext fun j =>
      (SkeinObject.isMovedTo_pushforward ..).column_map (A.isImmersionFamily j)
        fun _ _ => Eventually.of_forall fun _ => rfl))
  · exact (hW J).trans (congrArg RibbonPicture.iUnion (funext fun j =>
      (SkeinObject.isMovedTo_pushforward ..).column_map (A.isImmersionFamily j)
        fun _ _ => Eventually.of_forall fun _ => rfl))

variable {X Y : Fin n → SkeinObject V I S} {Z W : SkeinObject V I S}

/-- Diagrams moved along a path form a diagram. -/
lemma exists_isMoved (ha : A.IsPath a q₀ q₁) (hZ : A.IsArranged q₀ X Z)
    (hW : A.IsArranged q₁ Y W) (T : ∀ j, SkeinDiagram (X j) (Y j)) :
    ∃ U : SkeinDiagram Z W, A.IsMoved a T U :=
  (isPictureFamily_moved (G := fun _ => a) (ha.isHeightPath.smooth.comp contDiff_snd)
    (fun _ => ha) T hZ hW).exists_diagram 0

/-- The class of the diagrams moved along a path. -/
def move (ha : A.IsPath a q₀ q₁) (hZ : A.IsArranged q₀ X Z) (hW : A.IsArranged q₁ Y W)
    (T : ∀ j, SkeinDiagram (X j) (Y j)) :
    RibbonIsotopyCategory.obj Z ⟶ RibbonIsotopyCategory.obj W :=
  RibbonIsotopyCategory.mk (exists_isMoved ha hZ hW T).choose

variable [T2Space S]

/-- A diagram with the moved picture has this class. -/
lemma mk_eq_move (ha : A.IsPath a q₀ q₁) (hZ : A.IsArranged q₀ X Z) (hW : A.IsArranged q₁ Y W)
    {T : ∀ j, SkeinDiagram (X j) (Y j)} {U : SkeinDiagram Z W} (hU : A.IsMoved a T U) :
    RibbonIsotopyCategory.mk U = move ha hZ hW T :=
  RibbonIsotopyCategory.mk_eq_of_picture_eq
    (hU.trans (exists_isMoved ha hZ hW T).choose_spec.symm)

/-- Arrangements that move alike along their paths give one class. -/
lemma move_eq_of_motion_eq {Q' : Type*} [NormedAddCommGroup Q'] [NormedSpace ℝ Q']
    {B : Arrangement I S n Q'} {a' : ℝ → Q'} {r₀ r₁ : Q'} (ha : A.IsPath a q₀ q₁)
    (hb : B.IsPath a' r₀ r₁) (hZ : A.IsArranged q₀ X Z) (hW : A.IsArranged q₁ Y W)
    (hZ' : B.IsArranged r₀ X Z) (hW' : B.IsArranged r₁ Y W)
    (h : ∀ j t, A.motion j (a t) = B.motion j (a' t)) (T : ∀ j, SkeinDiagram (X j) (Y j)) :
    move ha hZ hW T = move hb hZ' hW' T := by
  refine mk_eq_move hb hZ' hW' ((exists_isMoved ha hZ hW T).choose_spec.trans ?_)
  have e : ∀ j, heightMap (A.motion j) a = heightMap (B.motion j) a' := fun j =>
    funext fun z => by simp only [heightMap, h]
  simp only [e]

/-- Homotopic paths give one class. -/
theorem move_homotopic {G : ℝ → ℝ → Q} (hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 p.2)
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, A.IsPath (G s) q₀ q₁) (hZ : A.IsArranged q₀ X Z)
    (hW : A.IsArranged q₁ Y W) (T : ∀ j, SkeinDiagram (X j) (Y j)) :
    move (hp 0 (by simp)) hZ hW T = move (hp 1 (by simp)) hZ hW T := by
  have hθ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hf := isPictureFamily_moved (G := fun s => G (Real.smoothTransition s))
    (hG.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
    (fun s => hp _ (hθ s)) T hZ hW
  refine RibbonIsotopyCategory.mk_eq_mk (hf.isIsotopic ?_ ?_)
  · simp only [Real.smoothTransition.zero]
    exact (exists_isMoved (hp 0 (by simp)) hZ hW T).choose_spec
  · simp only [Real.smoothTransition.one]
    exact (exists_isMoved (hp 1 (by simp)) hZ hW T).choose_spec

/-- Paths with allowed segments between them give one class. -/
theorem move_eq_of_convex (ha : A.IsPath a q₀ q₁) (hb : A.IsPath b q₀ q₁)
    (hseg : ∀ h, ∀ s ∈ Icc (0 : ℝ) 1, a h + s • (b h - a h) ∈ A.domain)
    (hZ : A.IsArranged q₀ X Z) (hW : A.IsArranged q₁ Y W) (T : ∀ j, SkeinDiagram (X j) (Y j)) :
    move ha hZ hW T = move hb hZ hW T := by
  have h := move_homotopic (G := fun s h => a h + s • (b h - a h))
    ((ha.isHeightPath.smooth.comp contDiff_snd).add (contDiff_fst.smul
      ((hb.isHeightPath.smooth.comp contDiff_snd).sub (ha.isHeightPath.smooth.comp contDiff_snd))))
    (fun s hs => ⟨ha.isHeightPath.lineMap hb.isHeightPath s, fun h => hseg h s hs⟩) hZ hW T
  simpa using h

/-- Isotopic diagrams give one class. -/
theorem move_congr (ha : A.IsPath a q₀ q₁) (hZ : A.IsArranged q₀ X Z) (hW : A.IsArranged q₁ Y W)
    {T T' : ∀ j, SkeinDiagram (X j) (Y j)} (h : ∀ j, (T j).IsIsotopic (T' j)) :
    move ha hZ hW T = move ha hZ hW T' := by
  classical
  have one : ∀ (R : ∀ j, SkeinDiagram (X j) (Y j)) (j : Fin n) (B C : SkeinDiagram (X j) (Y j)),
      B.IsIsotopic C → move ha hZ hW (update R j B) = move ha hZ hW (update R j C) := by
    intro R j B C hBC
    induction hBC with
    | refl B => rfl
    | symm B C _ ih => exact ih.symm
    | trans B C D _ _ ih ih' => exact ih.trans ih'
    | rel B C hBC =>
      obtain ⟨P, hP, hP0, hP1⟩ := hBC.exists_isPictureFamily
      let F : Fin n → ℝ → RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ) := fun k s =>
        (if k = j then P s else (R k).picture).map (heightMap (A.motion k) a)
      have hF : SkeinDiagram.IsPictureFamily Z W fun s => RibbonPicture.iUnion fun k => F k s := by
        refine SkeinDiagram.isPictureFamily_iUnion
          (X := fun k => A.moveObject q₀ k (X k)) (Y := fun k => A.moveObject q₁ k (Y k))
          (fun k => ?_) (fun s k l hkl => ?_) (fun J => ?_) fun J => ?_
        · have hk : SkeinDiagram.IsPictureFamily (X k) (Y k)
              fun s => if k = j then P s else (R k).picture := by
            by_cases hkj : k = j
            · subst hkj
              simpa using hP
            · simpa [hkj] using SkeinDiagram.isPictureFamily_const (R k)
          exact hk.map (contMDiff_heightMap (A.isImmersionFamily k) ha.isHeightPath.smooth)
            (injective_heightMap (A.isImmersionFamily k))
            (injective_mfderiv_heightMap (A.isImmersionFamily k) ha.isHeightPath.smooth)
            heightMap_snd (ha.isHeightPath.mapsEnds (A.isImmersionFamily k)
              (SkeinObject.isMovedTo_pushforward ..) (SkeinObject.isMovedTo_pushforward ..))
        · simp only [F]
          rw [RibbonPicture.points_map, RibbonPicture.points_map, disjoint_left]
          rintro _ ⟨x, -, rfl⟩ ⟨y, -, e⟩
          have h2 : y.2 = x.2 := (congrArg Prod.snd e :)
          have h1 : A.motion l (a y.2) y.1 = A.motion k (a x.2) x.1 := (congrArg Prod.fst e :)
          rw [h2] at h1
          exact A.disjoint _ (ha.mem x.2) k l hkl _ _ h1.symm
        · exact (hZ J).trans (congrArg RibbonPicture.iUnion (funext fun k =>
            (SkeinObject.isMovedTo_pushforward ..).column_map (A.isImmersionFamily k)
              fun _ _ => Eventually.of_forall fun _ => rfl))
        · exact (hW J).trans (congrArg RibbonPicture.iUnion (funext fun k =>
            (SkeinObject.isMovedTo_pushforward ..).column_map (A.isImmersionFamily k)
              fun _ _ => Eventually.of_forall fun _ => rfl))
      have hval : ∀ (D : SkeinDiagram (X j) (Y j)) (s : ℝ), P s = D.picture →
          ∀ k, (update R j D k).picture.map (heightMap (A.motion k) a) = F k s := by
        intro D s hD k
        by_cases hkj : k = j
        · subst hkj
          simp [F, hD]
        · simp [F, hkj]
      refine RibbonIsotopyCategory.mk_eq_mk (hF.isIsotopic ?_ ?_)
      · exact (exists_isMoved ha hZ hW _).choose_spec.trans
          (congrArg RibbonPicture.iUnion (funext (hval B 0 hP0)))
      · exact (exists_isMoved ha hZ hW _).choose_spec.trans
          (congrArg RibbonPicture.iUnion (funext (hval C 1 hP1)))
  suffices ∀ s : Finset (Fin n),
      move ha hZ hW T = move ha hZ hW (fun j => if j ∈ s then T' j else T j) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    refine ih.trans ?_
    have e := one (fun k => if k ∈ s then T' k else T k) j (T j) (T' j) (h j)
    have e₁ : update (fun k => if k ∈ s then T' k else T k) j (T j) =
        fun k => if k ∈ s then T' k else T k := by
      funext k
      by_cases hk : k = j
      · subst hk; simp [hj]
      · simp [hk]
    have e₂ : update (fun k => if k ∈ s then T' k else T k) j (T' j) =
        fun k => if k ∈ insert j s then T' k else T k := by
      funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    rwa [e₁, e₂] at e

omit [T2Space S] in
/-- A stack of moved diagrams is moved along the concatenated path. -/
theorem move_comp {Y' : Fin n → SkeinObject V I S} {W' : SkeinObject V I S}
    (ha : A.IsPath a q₀ q₁) (hb : A.IsPath b q₁ q₂) (hZ : A.IsArranged q₀ X Z)
    (hW : A.IsArranged q₁ Y W) (hW' : A.IsArranged q₂ Y' W')
    {T : ∀ j, SkeinDiagram (X j) (Y j)} {T' : ∀ j, SkeinDiagram (Y j) (Y' j)}
    {U : ∀ j, SkeinDiagram (X j) (Y' j)} (h : ∀ j, (T j).IsStack (T' j) (U j)) :
    move ha hZ hW T ≫ move hb hW hW' T' = move (ha.concat hb) hZ hW' U := by
  refine RibbonIsotopyCategory.mk_comp_mk ?_
  unfold SkeinDiagram.IsStack
  rw [(exists_isMoved ha hZ hW T).choose_spec, (exists_isMoved hb hW hW' T').choose_spec,
    (exists_isMoved (ha.concat hb) hZ hW' U).choose_spec, RibbonPicture.map_iUnion,
    RibbonPicture.map_iUnion, ← RibbonPicture.iUnion_union]
  refine congrArg RibbonPicture.iUnion (funext fun j => ?_)
  have hs := (h j).moved (A.isImmersionFamily j) ha.isHeightPath hb.isHeightPath
    (SkeinObject.isMovedTo_pushforward (A.motion j q₀) ((A.isImmersionFamily j).injective q₀)
      ((A.isImmersionFamily j).immersion q₀) (X j))
    (SkeinObject.isMovedTo_pushforward (A.motion j q₁) ((A.isImmersionFamily j).injective q₁)
      ((A.isImmersionFamily j).immersion q₁) (Y j))
    (SkeinObject.isMovedTo_pushforward (A.motion j q₂) ((A.isImmersionFamily j).injective q₂)
      ((A.isImmersionFamily j).immersion q₂) (Y' j))
  unfold SkeinDiagram.IsStack at hs
  rwa [SkeinDiagram.picture_moved, SkeinDiagram.picture_moved, SkeinDiagram.picture_moved] at hs

omit [T2Space S] in
/-- Vertical lines at rest are the identity. -/
theorem move_eq_id (hq : q ∈ A.domain) (hZ : A.IsArranged q X Z)
    {T : ∀ j, SkeinDiagram (X j) (X j)} (hT : ∀ j, (T j).IsVerticalLines) :
    move (isPath_const hq) hZ hZ T = 𝟙 (RibbonIsotopyCategory.obj Z) := by
  refine RibbonIsotopyCategory.mk_eq_id ?_
  refine (exists_isMoved (isPath_const hq) hZ hZ T).choose_spec.trans ?_
  refine (congrArg RibbonPicture.iUnion (funext fun j => ?_)).trans (hZ (Icc 0 1)).symm
  rw [show (T j).picture = _ from hT j]

/-- A change of time that fixes the two faces. -/
structure IsTimeChange (α : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ α
  ends : ∀ η : ℝ, 0 < η → ∃ δ, 0 < δ ∧ (∀ h ≤ δ, α h ≤ η) ∧ ∀ h, 1 - δ ≤ h → 1 - η ≤ α h

omit [IsManifold I ∞ S] [T2Space S] in
/-- A path after a change of time is a path. -/
lemma IsPath.comp (ha : A.IsPath a q₀ q₁) {α : ℝ → ℝ} (hα : IsTimeChange α) :
    A.IsPath (a ∘ α) q₀ q₁ := by
  obtain ⟨η, h0, ha0, ha1⟩ := ha.isHeightPath.ends
  obtain ⟨δ, hδ, hlo, hhi⟩ := hα.ends η h0
  exact ⟨⟨ha.isHeightPath.smooth.comp hα.smooth, δ, hδ, fun h hh => ha0 _ (hlo h hh),
    fun h hh => ha1 _ (hhi h hh)⟩, fun h => ha.mem _⟩

/-- A path and the same path after a change of time give one class. -/
theorem move_comp_time (ha : A.IsPath a q₀ q₁) {α : ℝ → ℝ} (hα : IsTimeChange α)
    (hZ : A.IsArranged q₀ X Z) (hW : A.IsArranged q₁ Y W) (T : ∀ j, SkeinDiagram (X j) (Y j)) :
    move (ha.comp hα) hZ hW T = move ha hZ hW T := by
  have hmix : ∀ s ∈ Icc (0 : ℝ) 1, IsTimeChange fun h => α h + s * (h - α h) := fun s hs => by
    refine ⟨hα.smooth.add (contDiff_const.mul (contDiff_id.sub hα.smooth)), fun η hη => ?_⟩
    obtain ⟨δ, hδ, hlo, hhi⟩ := hα.ends η hη
    refine ⟨min δ η, lt_min hδ hη, fun h hh => ?_, fun h hh => ?_⟩
    · nlinarith [hlo h (hh.trans (min_le_left _ _)), hh.trans (min_le_right δ η), hs.1, hs.2]
    · nlinarith [hhi h (by linarith [min_le_left δ η]), min_le_right δ η, hs.1, hs.2]
  have h := move_homotopic (G := fun s h => a (α h + s * (h - α h)))
    (ha.isHeightPath.smooth.comp ((hα.smooth.comp contDiff_snd).add
      (contDiff_fst.mul (contDiff_snd.sub (hα.smooth.comp contDiff_snd)))))
    (fun s hs => ha.comp (hmix s hs)) hZ hW T
  simpa [Function.comp_def] using h

/-- Moving diagrams and moving lines commute. -/
theorem move_natural {Z' W' : SkeinObject V I S} (ha : A.IsPath a q₀ q₁)
    (hZ : A.IsArranged q₀ X Z) (hW : A.IsArranged q₀ Y W) (hZ' : A.IsArranged q₁ X Z')
    (hW' : A.IsArranged q₁ Y W') (T : ∀ j, SkeinDiagram (X j) (Y j)) :
    move (isPath_const ha.mem_left) hZ hW T ≫ move ha hW hW' (fun j => .lines (Y j)) =
        move ha hZ hW' T ∧
      move ha hZ hZ' (fun j => .lines (X j)) ≫ move (isPath_const ha.mem_right) hZ' hW' T =
        move ha hZ hW' T := by
  obtain ⟨η, h0, ha0, ha1⟩ := ha.isHeightPath.ends
  constructor
  · choose U hU hst using fun j => (T j).exists_isIsotopic_isStack_lines
    rw [move_comp (isPath_const ha.mem_left) ha hZ hW hW' hst,
      ← move_congr _ hZ hW' hU, ← move_comp_time ha (α := fun h => 2 * h - 1)
        ⟨(contDiff_const.mul contDiff_id).sub contDiff_const, fun ε hε =>
          ⟨min ε 1 / 2, half_pos (lt_min hε one_pos),
            fun h hh => by linarith [min_le_right ε 1],
            fun h hh => by linarith [min_le_left ε 1]⟩⟩ hZ hW' T]
    refine move_eq_of_motion_eq _ _ _ _ _ _ (fun j t => congrArg (A.motion j) ?_) T
    simp [pathConcat, ha0 0 h0.le]
  · choose U hU hst using fun j => (T j).exists_isIsotopic_lines_isStack
    rw [move_comp ha (isPath_const ha.mem_right) hZ hZ' hW' hst,
      ← move_congr _ hZ hW' hU, ← move_comp_time ha (α := fun h => 2 * h)
        ⟨contDiff_const.mul contDiff_id, fun ε hε =>
          ⟨min ε 1 / 2, half_pos (lt_min hε one_pos),
            fun h hh => by linarith [min_le_left ε 1],
            fun h hh => by linarith [min_le_left ε 1, min_le_right ε 1]⟩⟩ hZ hW' T]
    refine move_eq_of_motion_eq _ _ _ _ _ _ (fun j t => congrArg (A.motion j) ?_) T
    simp [pathConcat]

omit [IsManifold I ∞ S] [T2Space S] in
/-- The reversed path. -/
lemma IsPath.reverse (ha : A.IsPath a q₀ q₁) : A.IsPath (fun h => a (1 - h)) q₁ q₀ := by
  obtain ⟨η, h0, ha0, ha1⟩ := ha.isHeightPath.ends
  exact ⟨⟨ha.isHeightPath.smooth.comp (contDiff_const.sub contDiff_id), η, h0,
    fun h hh => ha1 _ (by linarith), fun h hh => ha0 _ (by linarith)⟩, fun h => ha.mem _⟩

/-- Moving lines back undoes moving them forth. -/
theorem move_lines_comp_reverse (ha : A.IsPath a q₀ q₁) (hZ : A.IsArranged q₀ X Z)
    (hW : A.IsArranged q₁ X W) :
    move ha hZ hW (fun j => .lines (X j)) ≫ move ha.reverse hW hZ (fun j => .lines (X j)) =
      𝟙 (RibbonIsotopyCategory.obj Z) := by
  set τ : ℝ → ℝ := fun h => Real.smoothTransition (2 * h - 1 / 2) with hτ
  have hτs : ContDiff ℝ ∞ τ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hτ0 : ∀ h ≤ 1 / 4, τ h = 0 := fun h hh =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hτ1 : ∀ h, 3 / 4 ≤ h → τ h = 1 := fun h hh =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have htc : IsTimeChange τ := ⟨hτs, fun η hη => ⟨1 / 4, by norm_num,
    fun h hh => (hτ0 h hh).trans_le hη.le, fun h hh => by
      rw [hτ1 h (by linarith)]; linarith⟩⟩
  obtain ⟨η, h0, ha0, ha1⟩ := ha.isHeightPath.ends
  set β : ℝ → ℝ := fun h => τ (2 * h) - τ (2 * h - 1) with hβ
  have hβs : ContDiff ℝ ∞ β := (hτs.comp (contDiff_const.mul contDiff_id)).sub
    (hτs.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hp : ∀ s ∈ Icc (0 : ℝ) 1, A.IsPath (fun h => a ((1 - s) * β h)) q₀ q₀ := fun s _ => by
    refine ⟨⟨ha.isHeightPath.smooth.comp (contDiff_const.mul hβs), 1 / 8, by norm_num,
      fun h hh => ?_, fun h hh => ?_⟩, fun h => ha.mem _⟩
    · rw [hβ]; simp only
      rw [hτ0 _ (by linarith), hτ0 _ (by linarith), sub_self, mul_zero, ha0 0 h0.le]
    · rw [hβ]; simp only
      rw [hτ1 _ (by linarith), hτ1 _ (by linarith), sub_self, mul_zero, ha0 0 h0.le]
  have hh := move_homotopic (G := fun s h => a ((1 - s) * β h))
    (ha.isHeightPath.smooth.comp ((contDiff_const.sub contDiff_fst).mul
      (hβs.comp contDiff_snd))) hp hZ hZ fun j => SkeinDiagram.lines (X j)
  rw [← move_comp_time ha htc hZ hW, ← move_comp_time ha.reverse htc hW hZ,
    move_comp (ha.comp htc) (ha.reverse.comp htc) hZ hW hZ fun j =>
      SkeinDiagram.isStack_lines (X j)]
  refine (move_eq_of_motion_eq _ (hp 0 (by simp)) _ _ hZ hZ
    (fun j t => congrArg (A.motion j) ?_) _).trans (hh.trans
      ((move_eq_of_motion_eq _ (isPath_const ha.mem_left) _ _ hZ hZ
        (fun j t => congrArg _ ?_) _).trans
        (move_eq_id ha.mem_left hZ fun j => SkeinDiagram.isVerticalLines_lines (X j))))
  · simp only [pathConcat, Function.comp_apply, sub_zero, one_mul, hβ, hτ0 0 (by norm_num)]
    rcases le_or_gt t (1 / 2) with ht | ht
    · rw [hτ0 (2 * t - 1) (by linarith)]
      simp
    · rw [hτ1 (2 * t) (by linarith)]
      simp
  · simp [ha0 0 h0.le]

/-- The isomorphism given by moving lines along a path. -/
def moveIso (ha : A.IsPath a q₀ q₁) (hZ : A.IsArranged q₀ X Z) (hW : A.IsArranged q₁ X W) :
    RibbonIsotopyCategory.obj Z ≅ RibbonIsotopyCategory.obj W where
  hom := move ha hZ hW fun j => .lines (X j)
  inv := move ha.reverse hW hZ fun j => .lines (X j)
  hom_inv_id := move_lines_comp_reverse ha hZ hW
  inv_hom_id := by
    refine Eq.trans ?_ (move_lines_comp_reverse ha.reverse hW hZ)
    exact congrArg _ (move_eq_of_motion_eq _ _ _ _ _ _ (fun j t => by simp) _)

end Arrangement

end Canon

end
