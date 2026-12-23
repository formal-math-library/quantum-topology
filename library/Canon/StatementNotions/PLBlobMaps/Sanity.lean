import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.FurtherNotions.BlobMaps.BoundaryValues
import Canon.Lemmas.FurtherNotions.BlobMaps.SeamValues
import Canon.Lemmas.FurtherNotions.BlobMaps.UnionOfBalls
import Canon.Lemmas.StatementNotions.ChainPairing.Swap
import Canon.Lemmas.StatementNotions.PLBlobChain.Fields
import Canon.Lemmas.StatementNotions.PLBlobTensorProduct.Augmentation
import Canon.StatementNotions.PLBlobMaps
import Canon.StatementNotions.PLFields.Sanity

/-!
# Tests for the maps of blob complexes

* Gluing intervals, or two squares along a side: the boundary value of a field `x` glues to `c` if
  and only if `x` can be glued, with boundary value `c`.  A boundary value need not glue to
  anything, and it glues to at most one boundary value.
* Some chain map glues blob diagrams if and only if all fields with boundary values in `C` can be
  glued, with boundary values in `C'`.  There is exactly one, and zero is none.
* Gluing is functorial: the identity gives the identity, gluing in two steps is the composite, and
  gluing commutes with homeomorphisms.  Homeomorphisms give isomorphisms.
* Gluing is injective, but not on homology: maps from two intervals to the line.
* The blob complex is the direct sum over the boundary values.  For one boundary value of the glued
  manifold, the source of the gluing map is the direct sum over the fields on the seam.
* Two gluings can be done in either order.  Two intervals are joined to one, and a blob on the first
  becomes a blob on its first half.
* Some chain map unites blob diagrams only if the manifold is a disjoint union, and there is exactly
  one.  It is an isomorphism: the blob complex of a disjoint union is the tensor product of the blob
  complexes.  Uniting is natural, and commutative up to the sign of graded tensor products.
* Two blobs on different summands form a square: its sides join four fields.
* Over a field, the blob complex of a disjoint union of balls has no homology in positive degrees.
* Two intervals: the tensor product, and the union of two diagrams with one blob each.
-/

noncomputable section

namespace PLBlob.PLBlobMapsSanity

open CategoryTheory Function MonoidalCategory Set StatementNotions.ChainPairing FieldTheoryResults.BlobAction
open LocalRelations PLFieldsSanity PLManifoldSanity PLTopology SignedTuples SystemOfFields

universe w

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : LocalRelations S K)
  {X Y Z W V : Manifold (n + 1)} {C : Set (S.Field X.boundary)} {C' : Set (S.Field W.boundary)}
  {C'' : Set (S.Field V.boundary)}

/-! ### Boundary values that glue -/

/-- The boundary value on the glued manifold is unique. -/
theorem gluesTo_unique {g : Gluing X Z} {x : S.Field X} {c c' : S.Field Z.boundary}
    (h : S.GluesTo g (S.bd x) c) (h' : S.GluesTo g (S.bd x) c') : c = c' := by
  obtain ⟨z, hz, rfl⟩ := h.exists_splits x rfl
  obtain ⟨z', hz', rfl⟩ := h'.exists_splits x rfl
  exact bd_glue_eq S g hz.restricts_proj hz'.restricts_proj rfl

/-- Maps from finite manifolds are piecewise linear. -/
theorem isPL_of_zero {k : ℕ} {R : Manifold 0} {Y : Manifold k} (r : R → Y) : IsPL r := by
  have := (isTopologicalManifold R).discreteTopology
  exact isPL_iff.2 ⟨continuous_of_discreteTopology, fun x =>
    PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.const ℝ _ (r x).1)
      (by rw [nhds_discrete]; rfl)⟩

/-- A part of a finite manifold is a summand. -/
theorem exists_isSum_of_injective {R Y : Manifold 0} {r : R → Y} (hr : Function.Injective r) :
    ∃ (R' : Manifold 0) (r' : R' → Y), Manifold.IsSum r r' := by
  have := finite_zero Y
  let P : Set (Fin Y.ambientDim → ℝ) := Subtype.val '' (range r)ᶜ
  have hP (p : P) : p.1 ∈ Y.carrier := by
    obtain ⟨_, y, -, rfl⟩ := p
    exact y.2
  let r' (p : ofFinite P (toFinite P)) : Y := ⟨p.1, hP p⟩
  have hr' : range r' = (range r)ᶜ := by
    ext y
    constructor
    · rintro ⟨⟨_, y, hy, rfl⟩, rfl⟩
      exact hy
    · exact fun hy => ⟨⟨_, y, hy, rfl⟩, rfl⟩
  refine ⟨_, r', isPL_of_zero r, isPL_of_zero r', hr, fun p q h => Subtype.ext congr(($h).1), ?_⟩
  rw [hr']
  exact isCompl_compl

/-- A field that can be glued has the same restriction to both copies of the seam. -/
theorem exists_restricts_fst_snd {g : Gluing X Z} {x : S.Field X} {z : S.Field Z}
    (hz : S.Restricts g.proj z x) :
    ∃ y, S.Restricts g.fst (S.bd x) y ∧ S.Restricts g.snd (S.bd x) y := by
  obtain ⟨y, hy⟩ := S.exists_restricts_seam g z x hz
  have h : g.proj ∘ X.incl ∘ g.fst = g.proj ∘ X.incl ∘ g.snd :=
    funext fun p => (g.proj_eq_iff _ _).2 (.inr ⟨p, .inl ⟨rfl, rfl⟩⟩)
  exact ⟨y, S.restricts_of_comp g.isPL_fst (S.restricts_bd x) hy,
    S.restricts_of_comp g.isPL_snd (S.restricts_bd x)
      (S.restricts_of_comp (X.isPL_incl.comp g.isPL_snd) hz (h ▸ S.restricts_comp hz hy))⟩

/-- **Gluing intervals**: the boundary value of a field `x` glues to `c` if and only if `x` can be
glued and the glued field has the boundary value `c`. -/
theorem gluesTo_bd_iff {S : SystemOfFields 1} {X Z : Manifold 1} (g : Gluing X Z) {x : S.Field X}
    {c : S.Field Z.boundary} :
    S.GluesTo g (S.bd x) c ↔ ∃ z, S.Restricts g.proj z x ∧ S.bd z = c := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨z, hz, hc⟩ := h.exists_splits x rfl
    exact ⟨z, hz.restricts_proj, hc⟩
  · rintro ⟨z, hz, rfl⟩
    have hp (q : Z.boundary) : ∃ p, g.proj (X.incl p) = Z.incl q := by
      obtain ⟨x, hx⟩ := g.proj_surjective (Z.incl q)
      obtain ⟨p, rfl⟩ := g.mem_range_incl_of_proj (hx.symm ▸ mem_range_self q : g.proj x ∈ _)
      exact ⟨p, hx⟩
    choose r hr using hp
    have hinj : Function.Injective r := fun p q hpq => Z.incl_injective (by rw [← hr, hpq, hr])
    obtain ⟨R', r', hR⟩ := exists_isSum_of_injective hinj
    obtain ⟨a, ha⟩ := S.exists_restricts_summand hR (S.bd x)
    have h1 := S.restricts_comp hz (S.restricts_comp (S.restricts_bd x) ha)
    rw [show g.proj ∘ X.incl ∘ r = Z.incl from funext hr, S.restricts_incl_iff] at h1
    subst h1
    exact ⟨exists_restricts_fst_snd hz, _, r, id, _, isPL_of_zero r, hinj, surjective_id,
      fun p => (hr p).symm, ha, S.restricts_id _⟩

/-- **Gluing two squares along a side**: the rest of the boundary consists of two arcs, and the ends
of one are glued to the ends of the other. -/
theorem gluesTo_bd_square_iff {T : Type} [TopologicalSpace T] {X : Manifold 2} {i j : square → X}
    (h : Manifold.IsSum i j) {x : (maps 2 T).Field X} {c : (maps 2 T).Field square.boundary} :
    (maps 2 T).GluesTo (gluingOfCover h square.isCover_half) ((maps 2 T).bd x) c ↔
      ∃ z, (maps 2 T).Restricts (gluingOfCover h square.isCover_half).proj z x ∧
        (maps 2 T).bd z = c := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨z, hz, hc⟩ := h.exists_splits x rfl
    exact ⟨z, hz.restricts_proj, hc⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨R, k, l, hkl⟩ := exists_isSum interval interval
    obtain ⟨r, hr, hrk, hrl⟩ := IsSum.exists_desc hkl
      ((IsSum.isPL_boundaryLeft h).comp (square.isPL_side true))
      ((IsSum.isPL_boundaryLeft (IsSum.symm h)).comp (square.isPL_side false))
    obtain ⟨s, -, hsk, hsl⟩ := IsSum.exists_desc hkl (square.isPL_side true)
      (square.isPL_side false)
    have hb (b t) : square.half b (square.incl (square.side b t)) =
        square.incl (square.side b t) := square.ext (square.proj_half _ _) <| by
      show (_ + square.height b (square.level (square.point _ _))) / 2 = _
      rw [square.level_point]
      exact add_self_div_two _
    have hp (p) : square.incl (s p) =
        (gluingOfCover h square.isCover_half).proj (X.incl (r p)) := by
      rcases IsSum.exists_left_or_right hkl p with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rw [hsk, hrk]
        exact ((gluingOfCover_proj_left h _ _).trans (hb true t)).symm
      · rw [hsl, hrl]
        exact ((gluingOfCover_proj_right h _ _).trans (hb false t)).symm
    refine ⟨exists_restricts_fst_snd hz, R, r, s, ⟨((maps 2 T).bd x).1.comp ⟨r, hr.continuous⟩,
      one_le_two⟩, hr, fun p q hpq => ?_, fun y => ?_, hp, rfl, funext fun p => ?_⟩
    · replace hpq := congrArg X.incl hpq
      rcases IsSum.exists_left_or_right hkl p with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
        rcases IsSum.exists_left_or_right hkl q with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
        simp only [hrk, hrl, comp_apply, IsSum.incl_boundaryLeft] at hpq
      exacts [congrArg k (square.side_injective _ (square.incl_injective (h.injective_left hpq))),
        (IsSum.left_ne_right h _ _ hpq).elim, (IsSum.left_ne_right h _ _ hpq.symm).elim,
        congrArg l (square.side_injective _ (square.incl_injective (h.injective_right hpq)))]
    · obtain ⟨b, hb⟩ := (square.mem_range_incl_iff _).1 (mem_range_self y)
      have hy := (square.incl_injective (square.eq_side hb)).symm
      cases b
      exacts [⟨_, (hsl _).trans hy⟩, ⟨_, (hsk _).trans hy⟩]
    · exact (congrFun ((maps 2 T).restricts_bd x) (r p)).trans ((congrFun hz _).trans
        ((congrArg z.1 (hp p)).symm.trans (congrFun ((maps 2 T).restricts_bd z) (s p)).symm))

/-- Maps to a space that differ on the seam do not glue. -/
theorem not_gluesTo_of_ne {T : Type} [TopologicalSpace T] {g : Gluing X Z}
    {c : (maps (n + 1) T).Field X.boundary} {p : g.seam} (hp : c.1 (g.fst p) ≠ c.1 (g.snd p))
    (c' : (maps (n + 1) T).Field Z.boundary) : ¬(maps (n + 1) T).GluesTo g c c' :=
  fun ⟨⟨_, hy, hy'⟩, _⟩ => hp ((congrFun hy p).symm.trans (congrFun hy' p))

/-- Maps from the ends of two intervals to a space only glue if they agree at the inner ends. -/
theorem exists_forall_not_gluesTo : ∃ c : (maps 1 ℝ).Field twoIntervalsManifold.boundary,
    ∀ c', ¬(maps 1 ℝ).GluesTo joinIntervals c c' :=
  ⟨⟨⟨fun p => p.1 (0 : Fin 1), (continuous_apply 0).comp continuous_subtype_val⟩, zero_le_one⟩,
    not_gluesTo_of_ne (g := joinIntervals) (p := ⟨0, le_rfl, fun _ => zero_le_one⟩)
      (show (1 : ℝ) ≠ 2 by norm_num)⟩

/-! ### Gluing -/

/-- Some chain map **glues** blob diagrams if and only if all fields with boundary values in `C` can
be glued, with boundary values in `C'`. -/
theorem exists_isPushMap_iff {h : GluingSequence X W} :
    (∃ f : U.blobComplex C ⟶ U.blobComplex C', IsPushMap h f) ↔
      ∀ x, S.bd x ∈ C → ∃ w, S.Splits h w x ∧ S.bd w ∈ C' := by
  refine ⟨fun ⟨f, hf⟩ x hx => ?_, fun hC => (existsUnique_isPushMap U h hC).exists⟩
  obtain ⟨-, w, -, hw, -⟩ := hf 0 .ofIsEmpty x 0 (isDiagram_empty (by simp) hx)
  exact ⟨w, hw⟩

/-- **Exactly one chain map glues** blob diagrams. -/
theorem isPushMap_iff {h : GluingSequence X W} (hC) {f : U.blobComplex C ⟶ U.blobComplex C'} :
    IsPushMap h f ↔ f = U.push h hC :=
  ⟨fun hf => (existsUnique_isPushMap U h hC).unique hf (U.isPushMap_push h hC), fun hf =>
    hf ▸ U.isPushMap_push h hC⟩

/-- The value on a blob diagram, if the glued field and the images of the blobs and labels are
known. -/
theorem isPushMap_iff_forall {h : GluingSequence X W}
    (hC : ∀ x, S.bd x ∈ C → ∃ w, S.Splits h w x ∧ S.bd w ∈ C')
    {f : U.blobComplex C ⟶ U.blobComplex C'} : IsPushMap h f ↔
      ∀ {m : ℕ} {B : Fin m ↪ Blob X} {B' : Fin m ↪ Blob W} {x v w v'},
        U.IsDiagram C (entries B) x v → S.Restricts h.proj w x → S.IsImage h.proj B v B' v' →
          f.f m (U.chain C B x v) = U.chain C' B' w v' := by
  refine ⟨fun hf _ _ _ _ _ _ _ => hf.f_chain, fun hf m B x v hx => ?_⟩
  obtain ⟨w, hw, hwC⟩ := hC x hx.1.2
  have hB := (isImage_iff h.isPart_proj (B := B) (v := v) (B' := B.trans (pushEmb h))
    (v' := S.pushLabels h.proj v)).2 fun _ => ⟨rfl, rfl⟩
  exact ⟨_, w, _, ⟨hw, hwC⟩, hB, hf hx hw.restricts_proj hB⟩

/-- The fields that can be glued, with a given boundary value. -/
theorem splits_of_gluesTo {g : Gluing X Z} {c : S.Field Z.boundary} (x : S.Field X)
    (hx : S.bd x ∈ {b | S.GluesTo g b c}) :
    ∃ z, S.Splits (.glue g (.homeo (.refl _))) z x ∧ S.bd z ∈ ({c} : Set _) :=
  SystemOfFields.GluesTo.exists_splits hx x rfl

/-- **Gluing is injective**. -/
theorem push_injective {h : GluingSequence X W} (hC) (m : ℕ) :
    Injective ((U.push h hC : U.blobComplex C ⟶ U.blobComplex C').f m) :=
  LocalRelations.push_injective hC m

/-- The identity gives the identity. -/
theorem push_refl (hC) : U.push (.homeo (.refl _)) hC = 𝟙 (U.blobComplex C) :=
  push_eq_id rfl hC

/-- **Gluing in two steps**. -/
theorem push_comp {h : GluingSequence X W} {h' : GluingSequence W V} {h'' : GluingSequence X V}
    (e : h''.proj = h'.proj ∘ h.proj) (hC hC' hC'') :
    (U.push h hC : U.blobComplex C ⟶ U.blobComplex C') ≫ U.push h' hC' =
      (U.push h'' hC'' : U.blobComplex C ⟶ U.blobComplex C'') :=
  push_comp_push e hC hC' hC''

/-- Gluing is **natural** with respect to homeomorphisms. -/
theorem push_comp_homeo {V' : Manifold (n + 1)} {D : Set (S.Field V'.boundary)}
    {h : GluingSequence X W} {h' : GluingSequence V V'} {e : X.Homeo V} {e' : W.Homeo V'}
    (he : e' ∘ h.proj = h'.proj ∘ e) (hC hD hC'' hD') :
    (U.push h hC : U.blobComplex C ⟶ U.blobComplex C') ≫ U.push (.homeo e') hD =
      (U.push (.homeo e) hC'' : _ ⟶ U.blobComplex C'') ≫ (U.push h' hD' : _ ⟶ U.blobComplex D) :=
  push_comp_push_eq (h' := .homeo e') (k := .homeo e) he hC hD hC'' hD'

/-- **Homeomorphisms** give isomorphisms. -/
theorem isIso_push (e : X.Homeo W) (hC) (hC' : ∀ x, S.bd (S.map e x) ∈ C' → S.bd x ∈ C) :
    IsIso (U.push (.homeo e) hC : U.blobComplex C ⟶ U.blobComplex C') := by
  have h (w : S.Field W) (hw : S.bd w ∈ C') : ∃ x, S.Splits (.homeo e.symm) x w ∧ S.bd x ∈ C := by
    have : S.map e (S.map e.symm w) = w := S.restricts_homeo_iff.1 (S.restricts_map_symm e.symm w)
    exact ⟨S.map e.symm w, S.restricts_map _ w, hC' _ (this.symm ▸ hw)⟩
  exact ⟨U.push (.homeo e.symm) h,
    (push_comp_push (h := .homeo e) (h' := .homeo e.symm) (h'' := .homeo (.refl _))
      (funext fun x => (e.symm_apply_apply x).symm) hC h
        fun x hx => ⟨x, S.restricts_id x, hx⟩).trans (push_eq_id rfl _),
    (push_comp_push (h := .homeo e.symm) (h' := .homeo e) (h'' := .homeo (.refl _))
      (funext fun x => (e.apply_symm_apply x).symm) h hC
        fun x hx => ⟨x, S.restricts_id x, hx⟩).trans (push_eq_id rfl _)⟩

/-- A field is taken to the glued field. -/
theorem ofField_comp_push {h : GluingSequence X W} (hC) {x : S.Field X} (hx : S.bd x ∈ C)
    {w : S.Field W} (hw : S.Splits h w x) :
    U.ofField C x ≫ U.push h hC = (U.ofField C' w : _ ⟶ U.blobComplex C') :=
  LocalRelations.ofField_comp_push hC hx hw.restricts_proj

/-- Zero glues no fields. -/
theorem not_isPushMap_zero [Nontrivial K] {h : GluingSequence X W} {x : S.Field X}
    (hx : S.bd x ∈ C) : ¬IsPushMap h (0 : U.blobComplex C ⟶ U.blobComplex C') := fun h0 => by
  obtain ⟨w, hw, hwC⟩ := (exists_isPushMap_iff U).1 ⟨0, h0⟩ x hx
  exact ofField_eq_zero_iff.1 ((h0.ofField_comp hx hw.restricts_proj).symm.trans
    Limits.comp_zero) hwC

/-- Gluing is **not injective on homology**.  Two intervals are joined, and the fields are maps to
the line, identified if they have the same boundary value. -/
theorem exists_push_eq_d [Nontrivial K] (w : (maps 1 ℝ).Field (cubeManifold 1)) :
    let U := sumZero (maps 1 ℝ) K
    let C := {b | (maps 1 ℝ).GluesTo joinIntervals b ((maps 1 ℝ).bd w)}
    ∃ z : (U.blobComplex C).X 0, (∀ y, (U.blobComplex C).d 1 0 y ≠ z) ∧
      ∃ y, (U.blobComplex {(maps 1 ℝ).bd w}).d 1 0 y =
        (U.push (.glue joinIntervals (.homeo (.refl _))) splits_of_gluesTo).f 0 z := by
  intro U C
  have h0 : Continuous fun p : cubeManifold 1 => p.1 (0 : Fin 1) :=
    (continuous_apply 0).comp continuous_subtype_val
  let w' : (maps 1 ℝ).Field (cubeManifold 1) := ⟨w.1 + ⟨fun p => p.1 (0 : Fin 1) *
    (1 - p.1 (0 : Fin 1)), h0.mul (continuous_const.sub h0)⟩, le_rfl⟩
  have hw : (maps 1 ℝ).bd w = (maps 1 ℝ).bd w' := by
    refine ((maps 1 ℝ).restricts_incl_iff.1 (funext fun q => ?_)).symm
    refine (congrFun ((maps 1 ℝ).restricts_bd w) q).trans (left_eq_add.2 (mul_eq_zero.2 ?_))
    exact (Fin.exists_fin_one.1 ((range_incl_cubeManifold _).1 (Set.mem_range_self q))).imp_right
      fun h => sub_eq_zero.2 h.symm
  let p : C(twoIntervalsManifold, cubeManifold 1) := ⟨_, joinIntervals.isPL_proj.continuous⟩
  let x (w : (maps 1 ℝ).Field (cubeManifold 1)) : (maps 1 ℝ).Field twoIntervalsManifold :=
    ⟨w.1.comp p, le_rfl⟩
  have hx (z) (hz : (maps 1 ℝ).bd z = (maps 1 ℝ).bd w) : (maps 1 ℝ).bd (x z) ∈ C :=
    (gluesTo_bd_iff joinIntervals).2 ⟨z, rfl, hz⟩
  have h (z) (hz : (maps 1 ℝ).bd z = (maps 1 ℝ).bd w) :
      (U.push (.glue joinIntervals (.homeo (.refl _))) splits_of_gluesTo).f 0
        (U.chain C .ofIsEmpty (x z) 0) = U.chain {(maps 1 ℝ).bd w} .ofIsEmpty z 0 :=
    (isPushMap_push _ _ _).f_chain (isDiagram_empty (by simp) (hx z hz)) rfl nofun
  refine ⟨U.chain C .ofIsEmpty (x w) 0 - U.chain C .ofIsEmpty (x w') 0, fun y hy => ?_, ?_⟩
  · let q := joinIntervals.fst ⟨0, le_rfl, fun _ => zero_le_one⟩
    have h1 := congrFun ((maps 1 ℝ).restricts_bd (x w)) q
    rw [bd_eq_of_d_eq_sub (hx w rfl) (hx w' hw.symm) hy] at h1
    have h2 : PLManifoldSanity.join 1 * (1 - PLManifoldSanity.join 1) = 0 :=
      left_eq_add.1 (h1.symm.trans (congrFun ((maps 1 ℝ).restricts_bd (x w')) q))
    norm_num [PLManifoldSanity.join] at h2
  · obtain ⟨y, hy⟩ := exists_d_eq_sub (K := K) (isBall_cubeManifold 1) hw (Set.mem_singleton _)
    exact ⟨y, hy.trans ((congrArg₂ _ (h w rfl) (h w' hw.symm)).symm.trans (map_sub _ _ _).symm)⟩

/-- **The blob complex is the direct sum** over the boundary values. -/
theorem nonempty_isColimit_boundaryValues (C : Set (S.Field X.boundary)) :
    Nonempty (Limits.IsColimit (Limits.Cofan.mk (U.blobComplex C) fun c : C =>
      U.push (C := {c.1}) (.homeo (.refl _)) fun x hx => ⟨x, S.restricts_id x, hx ▸ c.2⟩)) :=
  FurtherNotions.BlobMaps.nonempty_isColimit (fun c => Set.singleton_subset_iff.2 c.2) fun b hb =>
    ⟨⟨b, hb⟩, rfl, fun _ h => Subtype.ext h.symm⟩

/-! ### The gluing map -/

section

variable {g : Gluing X W} (h : ∀ c ∈ C, ∃ c' ∈ C', S.GluesTo g c c') {m : ℕ} {B : Fin m ↪ Blob X}
  {B' : Fin m ↪ Blob W} {x : S.Field X} {v : ∀ b : Blob X, S.Field b.ball →₀ K} {w : S.Field W}
  {v' : ∀ b : Blob W, S.Field b.ball →₀ K}

/-- **The gluing map glues the field and keeps the blobs and their labels**. -/
theorem glue_chain (hx : U.IsDiagram C (entries B) x v) (hw : S.Restricts g.proj w x)
    (hB : S.IsImage g.proj B v B' v') :
    (U.glue g h).f m (U.chain C B x v) = U.chain C' B' w v' :=
  push_chain_of_isImage (h := .glue g (.homeo (.refl _))) _ hx hw hB

/-- In degree `0` the gluing map glues fields. -/
theorem glue_field (hx : S.bd x ∈ C) (hw : S.Restricts g.proj w x) :
    (U.glue g h).f 0 (U.chain C .ofIsEmpty x 0) = U.chain C' .ofIsEmpty w 0 :=
  glue_chain U h (isDiagram_empty (by simp) hx) hw nofun

/-- **The gluing map is injective**. -/
theorem glue_injective (m : ℕ) :
    Injective ((U.glue g h : U.blobComplex C ⟶ U.blobComplex C').f m) :=
  LocalRelations.push_injective (h := .glue g (.homeo (.refl _))) _ m

end

/-- **The sum over the fields on the seam**: the fields that glue to a field with boundary value `c`
have a restriction to the seam, and the blob complex is the direct sum over these restrictions. -/
theorem nonempty_isColimit_seam (g : Gluing X Z) (c : S.Field Z.boundary) :
    Nonempty (Limits.IsColimit (Limits.Cofan.mk (U.blobComplex {b | S.GluesTo g b c})
      fun a : S.Field g.seam => U.push (C := {b | S.GluesTo g b c ∧ S.Restricts g.fst b a})
        (.homeo (.refl _)) fun x hx => ⟨x, S.restricts_id x, hx.1⟩)) :=
  FurtherNotions.BlobMaps.nonempty_isColimit (fun _ _ hb => hb.1) fun _ hb =>
    let ⟨a, ha, h⟩ := FurtherNotions.BlobMaps.existsUnique_seam hb
    ⟨a, ⟨hb, ha⟩, fun a' ha' => h a' ha'.2⟩

/-- The boundary value of a field is determined by `c` and the restriction to the seam. -/
theorem bd_eq_of_gluesTo {g : Gluing X Z} {c : S.Field Z.boundary} {a : S.Field g.seam}
    {x x' : S.Field X} (hx : S.GluesTo g (S.bd x) c ∧ S.Restricts g.fst (S.bd x) a)
    (hx' : S.GluesTo g (S.bd x') c ∧ S.Restricts g.fst (S.bd x') a) : S.bd x = S.bd x' :=
  FurtherNotions.BlobMaps.bd_eq_of_gluesTo hx.1 hx'.1 hx.2 hx'.2

/-- **Gluing two times**, in one order or the other. -/
theorem glue_comp_glue {D : Set (S.Field Z.boundary)} {g : Gluing X W} {g' : Gluing W V}
    {k : Gluing X Z} {k' : Gluing Z V} (e : g'.proj ∘ g.proj = k'.proj ∘ k.proj)
    (h : ∀ c ∈ C, ∃ c' ∈ C', S.GluesTo g c c') (h' : ∀ c ∈ C', ∃ c' ∈ C'', S.GluesTo g' c c')
    (hk : ∀ c ∈ C, ∃ c' ∈ D, S.GluesTo k c c') (hk' : ∀ c ∈ D, ∃ c' ∈ C'', S.GluesTo k' c c') :
    U.glue g h ≫ U.glue g' h' = U.glue k hk ≫ U.glue k' hk' :=
  push_comp_push_eq (h := .glue g (.homeo (.refl _))) (h' := .glue g' (.homeo (.refl _)))
    (k := .glue k (.homeo (.refl _))) (k' := .glue k' (.homeo (.refl _))) e _ _ _ _

/-- **Two intervals with one blob**: the intervals `[0, 1]` and `[2, 3]` are joined to `[0, 1]`, and
the blob `[0, 1]` becomes `[0, 1/2]`. -/
theorem exists_glue_joinIntervals {S : SystemOfFields 1} (U : LocalRelations S K)
    {C : Set (S.Field twoIntervalsManifold.boundary)} {C' : Set (S.Field (cubeManifold 1).boundary)}
    (h : ∀ c ∈ C, ∃ c' ∈ C', S.GluesTo joinIntervals c c') {B : Fin 1 ↪ Blob twoIntervalsManifold}
    (hB : range (B 0).map = {p | p.1 (0 : Fin 1) ≤ 1}) {x v z} (hx : U.IsDiagram C (entries B) x v)
    (hz : S.Restricts joinIntervals.proj z x) :
    ∃ (B' : Fin 1 ↪ Blob (cubeManifold 1)) (v' : ∀ b : Blob (cubeManifold 1), S.Field b.ball →₀ K),
      range (B' 0).map = {p | p.1 (0 : Fin 1) ≤ 1 / 2} ∧
        (U.glue joinIntervals h).f 1 (U.chain C B x v) = U.chain C' B' z v' := by
  obtain ⟨B', w, v', ⟨hw, -⟩, hB', e⟩ := isPushMap_push (C' := C') U (.glue joinIntervals
    (.homeo (.refl _))) _ 1 B x v hx
  obtain rfl := S.eq_of_restricts_surjective joinIntervals.proj_surjective hz hw.restricts_proj
  obtain ⟨k, hk, -⟩ := hB' 0
  have h1 : range (B' 0).map = joinIntervals.proj '' {p | p.1 (0 : Fin 1) ≤ 1} := by
    rw [← (EquivLike.surjective k).range_comp, hk, ← hB]
    exact range_comp _ _
  refine ⟨B', v', h1.trans (Set.ext fun q => ⟨?_, fun hq => ?_⟩), e⟩
  · rintro ⟨p, hp : p.1 (0 : Fin 1) ≤ 1, rfl⟩
    show PLManifoldSanity.join (p.1 (0 : Fin 1)) ≤ 1 / 2
    obtain ⟨-, -, h⟩ | ⟨h, -, -⟩ := join_cases p.2 <;> linarith
  · replace hq : q.1 (0 : Fin 1) ≤ 1 / 2 := hq
    have h1 : 2 * q.1 (0 : Fin 1) ≤ 1 := by linarith
    have hp : (fun _ : Fin 1 => 2 * q.1 (0 : Fin 1)) ∈ twoIntervals :=
      Or.inl ⟨fun _ => mul_nonneg zero_le_two (q.2.1 0), fun _ => h1⟩
    refine ⟨⟨_, hp⟩, h1, Subtype.ext (funext (Fin.forall_fin_one.2 ?_))⟩
    obtain ⟨-, -, h⟩ | ⟨h, -, -⟩ := join_cases hp
    · exact h.trans (by ring)
    · linarith

/-! ### Disjoint unions -/

section Sum

variable {i : X → Z} {j : Y → Z} (h : Manifold.IsSum i j) {D : Set (S.Field Y.boundary)}
  {E : Set (S.Field Z.boundary)} (hE : ∀ x y z, S.Restricts i z x → S.Restricts j z y →
    S.bd x ∈ C → S.bd y ∈ D → S.bd z ∈ E)

/-- **Exactly one chain map unites** blob diagrams. -/
theorem isSumMap_iff {f : U.blobComplex C ⊗ U.blobComplex D ⟶ U.blobComplex E} :
    IsSumMap i j f ↔ f = U.sum h hE :=
  ⟨fun hf => (existsUnique_isSumMap U h hE).unique hf (U.isSumMap_sum h hE), fun hf =>
    hf ▸ U.isSumMap_sum h hE⟩

/-- Some chain map **unites** blob diagrams if and only if `Z` is the disjoint union of `X` and `Y`,
and unions of fields with boundary values in `C` and `D` have boundary values in `E`. -/
theorem exists_isSumMap_iff :
    (∃ f : U.blobComplex C ⊗ U.blobComplex D ⟶ U.blobComplex E, IsSumMap i j f) ↔
      Manifold.IsSum i j ∧ ∀ x y z, S.Restricts i z x → S.Restricts j z y → S.bd x ∈ C →
        S.bd y ∈ D → S.bd z ∈ E := by
  refine ⟨fun ⟨f, h, hf⟩ => ⟨h, fun x y z hx hy hC hD => ?_⟩, fun ⟨h, hE⟩ =>
    (existsUnique_isSumMap U h hE).exists⟩
  obtain ⟨-, z', -, ⟨hx', hy', hz⟩, -⟩ := hf 0 0 .ofIsEmpty .ofIsEmpty x 0 y 0
    (isDiagram_empty (by simp) hC) (isDiagram_empty (by simp) hD)
  exact S.eq_of_restricts_summands h hx hy hx' hy' ▸ hz

/-- Two fields are taken to their union. -/
theorem ofField_tensor_comp_sum {x : S.Field X} {y : S.Field Y} {z : S.Field Z} (hx : S.bd x ∈ C)
    (hy : S.bd y ∈ D) (hxz : S.Restricts i z x) (hyz : S.Restricts j z y) :
    (U.ofField C x ⊗ₘ U.ofField D y) ≫ U.sum h hE = (λ_ _).hom ≫ U.ofField E z :=
  (U.isSumMap_sum h hE).ofField_tensor_comp hx hy hxz hyz

/-- **The blob complex of a disjoint union** is the tensor product of the blob complexes: a chain
map that unites blob diagrams is an isomorphism, if the boundary values in `E` are the unions of
those in `C` and in `D`. -/
theorem isIso_of_isSumMap {f : U.blobComplex C ⊗ U.blobComplex D ⟶ U.blobComplex E}
    (hf : IsSumMap i j f) (hE' : ∀ x y z, S.Restricts i z x → S.Restricts j z y →
      (S.bd z ∈ E ↔ S.bd x ∈ C ∧ S.bd y ∈ D)) : IsIso f :=
  hf.isIso hE'

/-- The chain map of a disjoint union is an isomorphism. -/
theorem isIso_sum (hE' : ∀ x y z, S.Restricts i z x → S.Restricts j z y →
    (S.bd z ∈ E ↔ S.bd x ∈ C ∧ S.bd y ∈ D)) : IsIso (U.sum h hE) :=
  isIso_of_isSumMap U (U.isSumMap_sum h hE) hE'

include h in
/-- **One boundary value**: let `z` be the union of the fields `x` and `y`.  The blob complex for the
boundary value of `z` is the tensor product of those for the boundary values of `x` and of `y`. -/
theorem exists_isSumMap_bd {x : S.Field X} {y : S.Field Y} {z : S.Field Z}
    (hxz : S.Restricts i z x) (hyz : S.Restricts j z y) :
    ∃ f : U.blobComplex {S.bd x} ⊗ U.blobComplex {S.bd y} ⟶ U.blobComplex {S.bd z},
      IsSumMap i j f ∧ IsIso f := by
  have hC (x' y' z') (hx' : S.Restricts i z' x') (hy' : S.Restricts j z' y') :
      S.bd z' ∈ ({S.bd z} : Set _) ↔
        S.bd x' ∈ ({S.bd x} : Set _) ∧ S.bd y' ∈ ({S.bd y} : Set _) :=
    ⟨fun hz => ⟨S.bd_eq_of_restricts_summand h hx' hxz hz,
      S.bd_eq_of_restricts_summand (IsSum.symm h) hy' hyz hz⟩,
      fun ⟨h₁, h₂⟩ => S.bd_eq_of_summands h hx' hxz hy' hyz h₁ h₂⟩
  exact ⟨_, U.isSumMap_sum h fun x' y' z' hx' hy' h₁ h₂ => (hC x' y' z' hx' hy').2 ⟨h₁, h₂⟩,
    isIso_sum U h _ hC⟩

/-- Zero unites no fields. -/
theorem not_isSumMap_zero [Nontrivial K] {x : S.Field X} {y : S.Field Y} (hx : S.bd x ∈ C)
    (hy : S.bd y ∈ D) :
    ¬IsSumMap i j (0 : U.blobComplex C ⊗ U.blobComplex D ⟶ U.blobComplex E) := fun h0 => by
  obtain ⟨z, hxz, hyz⟩ := S.exists_sum h0.1 x y
  have := (h0.ofField_tensor_comp hx hy hxz hyz).symm.trans Limits.comp_zero
  rw [← Limits.comp_zero (f := (λ_ _).hom), cancel_epi] at this
  exact ofField_eq_zero_iff.1 this
    (((exists_isSumMap_iff U).1 ⟨0, h0⟩).2 x y z hxz hyz hx hy)

/-- Uniting is **natural**: gluing two summands, and uniting them, is gluing their union. -/
theorem push_tensor_push_comp_sum {X' Y' Z' : Manifold (n + 1)} {i' : X' → Z'} {j' : Y' → Z'}
    (h' : Manifold.IsSum i' j') {s : GluingSequence X X'} {t : GluingSequence Y Y'}
    {r : GluingSequence Z Z'} (hi : r.proj ∘ i = i' ∘ s.proj) (hj : r.proj ∘ j = j' ∘ t.proj)
    {C' : Set (S.Field X'.boundary)} {D' : Set (S.Field Y'.boundary)}
    {E' : Set (S.Field Z'.boundary)} (hC hD hE' hE'') :
    ((U.push s hC : U.blobComplex C ⟶ U.blobComplex C') ⊗ₘ
      (U.push t hD : U.blobComplex D ⟶ U.blobComplex D')) ≫ U.sum h' hE' =
        U.sum h hE ≫ (U.push r hE'' : _ ⟶ U.blobComplex E') := by
  refine tensor_hom_ext fun {p q} B B' x v y u hx hy => ?_
  obtain ⟨x', hx', -⟩ := hC x hx.1.2
  obtain ⟨y', hy', -⟩ := hD y hy.1.2
  obtain ⟨z, hxz, hyz⟩ := S.exists_sum h' x' y'
  have hB := (isImage_iff s.isPart_proj (B := B) (v := v) (B' := B.trans (pushEmb s))
    (v' := S.pushLabels s.proj v)).2 fun _ => ⟨rfl, rfl⟩
  have hB' := (isImage_iff t.isPart_proj (B := B') (v := u) (B' := B'.trans (pushEmb t))
    (v' := S.pushLabels t.proj u)).2 fun _ => ⟨rfl, rfl⟩
  obtain ⟨hl, hr⟩ := (isImage_union_iff h' (B := B.trans (pushEmb s)) (B' := B'.trans (pushEmb t))
    (w := fun c => S.pushLabels i' (S.pushLabels s.proj v) c +
      S.pushLabels j' (S.pushLabels t.proj u) c)).2 ⟨rfl, fun _ => rfl⟩
  rw [pairing_tensorHom, push_chain U s hC hx hx', push_chain U t hD hy hy',
    pairing_sum_chain U h' hE' rfl (isDiagram_of_isImage hC hx hx' hB)
      (isDiagram_of_isImage hD hy hy' hB') hxz hyz]
  exact (pairing_sum_comp_push h hE hE'' hx hy (hi ▸ S.restricts_comp hxz hx'.restricts_proj)
    (hj ▸ S.restricts_comp hyz hy'.restricts_proj) (hi ▸ hl.comp hB) (hj ▸ hr.comp hB')).symm

/-- Uniting is natural for all chain maps that glue, and that unite, blob diagrams. -/
theorem tensor_comp_of_isPushMap {X' Y' Z' : Manifold (n + 1)} {i' : X' → Z'} {j' : Y' → Z'}
    {s : GluingSequence X X'} {t : GluingSequence Y Y'} {r : GluingSequence Z Z'}
    (hi : r.proj ∘ i = i' ∘ s.proj) (hj : r.proj ∘ j = j' ∘ t.proj)
    {a : U.blobComplex C ⟶ U.blobComplex .univ} {b : U.blobComplex D ⟶ U.blobComplex .univ}
    {c : U.blobComplex .univ ⟶ U.blobComplex .univ} {f f'} (ha : IsPushMap s a) (hb : IsPushMap t b)
    (hc : IsPushMap r c) (hf : IsSumMap i j f) (hf' : IsSumMap i' j' f') :
    (a ⊗ₘ b) ≫ f' = f ≫ c := by
  obtain ⟨h, hE⟩ := (exists_isSumMap_iff U).1 ⟨f, hf⟩
  obtain ⟨h', hE'⟩ := (exists_isSumMap_iff U).1 ⟨f', hf'⟩
  rw [(isPushMap_iff U ((exists_isPushMap_iff U).1 ⟨a, ha⟩)).1 ha,
    (isPushMap_iff U ((exists_isPushMap_iff U).1 ⟨b, hb⟩)).1 hb,
    (isPushMap_iff U ((exists_isPushMap_iff U).1 ⟨c, hc⟩)).1 hc, (isSumMap_iff U h hE).1 hf,
    (isSumMap_iff U h' hE').1 hf']
  exact push_tensor_push_comp_sum U h hE h' hi hj _ _ _ _

/-- Uniting is **commutative**, up to the sign of graded tensor products. -/
theorem swap_comp_sum (h' : Manifold.IsSum j i) (hE') :
    swap (U.blobComplex C) (U.blobComplex D) ≫ U.sum h' hE' = U.sum h hE := by
  refine tensor_hom_ext fun {p q} B B' x v y u hx hy => ?_
  obtain ⟨z, hxz, hyz⟩ := S.exists_sum h x y
  rw [pairing_swap _ rfl (add_comm q p), pairing_sum_chain U h' hE' (add_comm q p) hy hx hyz hxz,
    pairing_sum_chain U h hE rfl hx hy hxz hyz]
  let ρ : Equiv.Perm (Fin (p + q)) := (places rfl).symm.trans
    ((Equiv.sumComm (Fin p) (Fin q)).trans (places (add_comm q p)))
  have hρ : Equiv.Perm.sign ρ = (-1) ^ (p * q) :=
    sign_finSumFinEquiv_sumComm rfl (add_comm q p) rfl
  have h1 : append (Blob.sumEmb h) rfl B B' =
      reorder (append (Blob.sumEmb h') (add_comm q p) B' B) ρ := by
    refine DFunLike.ext _ _ fun l => ?_
    obtain ⟨l, rfl⟩ := (places (rfl : p + q = p + q)).surjective l
    have : ρ (places rfl l) = places (add_comm q p) l.swap := by simp [ρ]
    rw [append_places, Embedding.trans_apply, Equiv.toEmbedding_apply, this, append_places]
    cases l <;> rfl
  rw [h1, LocalRelations.chain_reorder, hρ, funext fun c => add_comm (S.pushLabels j u c) _,
    ← Int.cast_smul_eq_zsmul K]
  push_cast
  rfl

/-- **Squares**.  Let `a` join two fields on `X`, and let `b` join two fields on `Y`.  The boundary
of their union consists of four sides, which join the four unions of the fields. -/
theorem exists_d_pairing_sum {x : Fin 2 → S.Field X} {y : Fin 2 → S.Field Y}
    {z : Fin 2 → Fin 2 → S.Field Z} (hx : ∀ k, S.bd (x k) ∈ C) (hy : ∀ l, S.bd (y l) ∈ D)
    (hxz : ∀ k l, S.Restricts i (z k l) (x k)) (hyz : ∀ k l, S.Restricts j (z k l) (y l))
    {a : (U.blobComplex C).X 1} {b : (U.blobComplex D).X 1}
    (ha : (U.blobComplex C).d 1 0 a = U.chain C .ofIsEmpty (x 1) 0 - U.chain C .ofIsEmpty (x 0) 0)
    (hb : (U.blobComplex D).d 1 0 b = U.chain D .ofIsEmpty (y 1) 0 - U.chain D .ofIsEmpty (y 0) 0) :
    ∃ s t : Fin 2 → (U.blobComplex E).X 1,
      (U.blobComplex E).d 2 1 (pairing (U.sum h hE) rfl a b) = s 1 - s 0 - (t 1 - t 0) ∧
        (∀ k, (U.blobComplex E).d 1 0 (s k) =
          U.chain E .ofIsEmpty (z k 1) 0 - U.chain E .ofIsEmpty (z k 0) 0) ∧
        ∀ l, (U.blobComplex E).d 1 0 (t l) =
          U.chain E .ofIsEmpty (z 1 l) 0 - U.chain E .ofIsEmpty (z 0 l) 0 := by
  have hz (k l) : pairing (U.sum h hE) (zero_add 0) (U.chain C .ofIsEmpty (x k) 0)
      (U.chain D .ofIsEmpty (y l) 0) = U.chain E .ofIsEmpty (z k l) 0 := by
    rw [pairing_sum_chain U h hE _ (isDiagram_empty (by simp) (hx k))
      (isDiagram_empty (by simp) (hy l)) (hxz k l) (hyz k l),
      Subsingleton.elim (append _ _ _ _) .ofIsEmpty]
    exact chain_congr nofun
  refine ⟨fun k => pairing (U.sum h hE) (zero_add 1) (U.chain C .ofIsEmpty (x k) 0) b,
    fun l => pairing (U.sum h hE) (add_zero 1) a (U.chain D .ofIsEmpty (y l) 0), ?_, fun k => ?_,
      fun l => ?_⟩
  · have h1 := pairing_leibniz (U.sum h hE) (rfl : 1 + 1 = 2) (m := 1) rfl a b
    rw [dif_pos rfl, dif_pos rfl, pow_one, neg_smul, one_smul, ← sub_eq_add_neg] at h1
    exact h1.trans (congrArg₂ (· - ·)
      ((congrArg (pairing (U.sum h hE) (zero_add 1) · b) ha).trans (LinearMap.map_sub₂ ..))
      ((congrArg (pairing (U.sum h hE) (add_zero 1) a) hb).trans (map_sub ..)))
  · have h1 := pairing_leibniz (U.sum h hE) (zero_add 1) (m := 0) rfl
      (U.chain C .ofIsEmpty (x k) 0) b
    rw [dif_neg (by simp), zero_add, dif_pos rfl, pow_zero, one_smul] at h1
    exact h1.trans ((congrArg (pairing (U.sum h hE) (zero_add 0) _) hb).trans
      ((map_sub ..).trans (congrArg₂ (· - ·) (hz k 1) (hz k 0))))
  · have h1 := pairing_leibniz (U.sum h hE) (add_zero 1) (m := 0) rfl a
      (U.chain D .ofIsEmpty (y l) 0)
    rw [dif_pos (show 1 - 1 + 0 = 0 from rfl), dif_neg (by simp), smul_zero, add_zero] at h1
    exact h1.trans ((congrArg (pairing (U.sum h hE) (zero_add 0) · _) ha).trans
      ((LinearMap.map_sub₂ ..).trans (congrArg₂ (· - ·) (hz 1 l) (hz 0 l))))

/-- The chain `a` of degree one **joins** the field `x` to the field `y`: its boundary is
`y - x`. -/
def Joins (U : LocalRelations S K) (C : Set (S.Field X.boundary)) (a : (U.blobComplex C).X 1)
    (x y : S.Field X) : Prop :=
  S.bd x ∈ C ∧ S.bd y ∈ C ∧
    (U.blobComplex C).d 1 0 a = U.chain C .ofIsEmpty y 0 - U.chain C .ofIsEmpty x 0

/-- The chain `c` of degree two is a **square** with the corners `z`: its boundary consists of four
sides, which join the corners. -/
def IsSquare (U : LocalRelations S K) (E : Set (S.Field Z.boundary)) (c : (U.blobComplex E).X 2)
    (z : Fin 2 → Fin 2 → S.Field Z) : Prop :=
  ∃ s t : Fin 2 → (U.blobComplex E).X 1, (∀ k, Joins U E (s k) (z k 0) (z k 1)) ∧
    (∀ l, Joins U E (t l) (z 0 l) (z 1 l)) ∧
      (U.blobComplex E).d 2 1 c = s 1 - s 0 - (t 1 - t 0)

/-- The union of two chains, each of which joins two fields, is a square: its corners are the four
unions of the fields. -/
theorem isSquare_pairing {f : U.blobComplex C ⊗ U.blobComplex D ⟶ U.blobComplex E}
    (hf : IsSumMap i j f) {x : Fin 2 → S.Field X} {y : Fin 2 → S.Field Y}
    {z : Fin 2 → Fin 2 → S.Field Z} (hxz : ∀ k l, S.Restricts i (z k l) (x k))
    (hyz : ∀ k l, S.Restricts j (z k l) (y l)) {a b} (ha : Joins U C a (x 0) (x 1))
    (hb : Joins U D b (y 0) (y 1)) : IsSquare U E (pairing f rfl a b) z := by
  obtain ⟨h, hE⟩ := (exists_isSumMap_iff U).1 ⟨f, hf⟩
  obtain rfl := (isSumMap_iff U h hE).1 hf
  have hx : ∀ k, S.bd (x k) ∈ C := Fin.forall_fin_two.2 ⟨ha.1, ha.2.1⟩
  have hy : ∀ l, S.bd (y l) ∈ D := Fin.forall_fin_two.2 ⟨hb.1, hb.2.1⟩
  have hz (k l) : S.bd (z k l) ∈ E := hE _ _ _ (hxz k l) (hyz k l) (hx k) (hy l)
  obtain ⟨s, t, hst, hs, ht⟩ := exists_d_pairing_sum U h hE hx hy hxz hyz ha.2.2 hb.2.2
  exact ⟨s, t, fun k => ⟨hz k 0, hz k 1, hs k⟩, fun l => ⟨hz 0 l, hz 1 l, ht l⟩, hst⟩

include h in
/-- Over a field, the blob complex of a disjoint union has no homology in positive degrees if those
of the summands have none, for instance if they are **balls**. -/
theorem exactAt_of_isSum {K : Type w} [Field K] {U : LocalRelations S K}
    (hX : ∀ (a : S.Field X.boundary) m, (U.blobComplex {a}).ExactAt (m + 1))
    (hY : ∀ (b : S.Field Y.boundary) m, (U.blobComplex {b}).ExactAt (m + 1))
    (c : S.Field Z.boundary) (m : ℕ) : (U.blobComplex {c}).ExactAt (m + 1) :=
  FurtherNotions.BlobMaps.exactAt_of_isSum h hX hY c m

end Sum

/-- **Two intervals**: a chain map unites the blob diagrams on `[0, 1]` and on `[2, 3]`, and it is an
isomorphism, so that the blob complex of two intervals is the tensor product of those of the
intervals. -/
theorem exists_isSumMap_twoIntervals {S : SystemOfFields 1} (U : LocalRelations S K) :
    ∃ (i j : cubeManifold 1 → twoIntervalsManifold)
      (f : U.blobComplex .univ ⊗ U.blobComplex .univ ⟶ U.blobComplex .univ),
        (∀ p, (i p).1 (0 : Fin 1) = p.1 0) ∧ (∀ p, (j p).1 (0 : Fin 1) = p.1 0 + 2) ∧
          IsSumMap i j f ∧ IsIso f := by
  obtain ⟨i, j, h, hi, hj⟩ := PLManifoldSanity.exists_isSum
  exact ⟨i, j, U.sum h fun _ _ _ _ _ _ _ => Set.mem_univ _, hi, hj, U.isSumMap_sum h _,
    isIso_sum U h _ (by simp)⟩

/-- **Two intervals with one blob each**: in the union `[0, 1] ∪ [2, 3]` the first blob is `[0, 1]`
and the second is `[2, 3]`. -/
theorem exists_pairing_sum_twoIntervals {S : SystemOfFields 1} (U : LocalRelations S K)
    {i j : cubeManifold 1 → twoIntervalsManifold} (h : Manifold.IsSum i j)
    (hi : ∀ p, (i p).1 (0 : Fin 1) = p.1 0) (hj : ∀ p, (j p).1 (0 : Fin 1) = p.1 0 + 2)
    {B B' : Fin 1 ↪ Blob (cubeManifold 1)} (hB : Surjective (B 0).map) (hB' : Surjective (B' 0).map)
    {x v y u z} (hx : U.IsDiagram .univ (entries B) x v) (hy : U.IsDiagram .univ (entries B') y u)
    (hxz : S.Restricts i z x) (hyz : S.Restricts j z y) :
    ∃ (D : Fin 2 ↪ Blob twoIntervalsManifold) (w : ∀ b : Blob twoIntervalsManifold,
      S.Field b.ball →₀ K),
      Set.range (D 0).map = {p | p.1 (0 : Fin 1) ≤ 1} ∧
        Set.range (D 1).map = {p | 2 ≤ p.1 (0 : Fin 1)} ∧
          pairing (U.sum h (C'' := .univ) fun _ _ _ _ _ _ _ => trivial) rfl (U.chain .univ B x v)
            (U.chain .univ B' y u) = U.chain .univ D z w := by
  obtain ⟨D, z', w, ⟨hx', hy', -⟩, ⟨hD, hD'⟩, e⟩ :=
    (U.isSumMap_sum h (C'' := .univ) fun _ _ _ _ _ _ _ => trivial).2 1 1 B B' x v y u hx hy
  obtain rfl := S.eq_of_restricts_summands h hxz hyz hx' hy'
  have key {b : Blob (cubeManifold 1)} (hb : Surjective b.map) {c : Blob twoIntervalsManifold}
      {k : cubeManifold 1 → twoIntervalsManifold} {P : b.ball.Homeo c.ball → Prop}
      (hc : ∃ e : b.ball.Homeo c.ball, c.map ∘ e = k ∘ b.map ∧ P e) :
      Set.range c.map = Set.range k := by
    obtain ⟨e, he, -⟩ := hc
    rw [← (EquivLike.surjective e).range_comp, he, hb.range_comp]
  have h01 (p : cubeManifold 1) : 0 ≤ p.1 (0 : Fin 1) ∧ p.1 (0 : Fin 1) ≤ 1 := ⟨p.2.1 0, p.2.2 0⟩
  refine ⟨D, w, (key hB (hD 0)).trans (Set.ext fun p => ⟨?_, fun hp => ?_⟩),
    (key hB' (hD' 0)).trans (Set.ext fun p => ⟨?_, fun hp => ?_⟩), e⟩
  · rintro ⟨q, rfl⟩
    exact (hi q).trans_le (h01 q).2
  · obtain ⟨q, hq⟩ | ⟨q, rfl⟩ := PLTopology.IsSum.exists_left_or_right h p
    · exact ⟨q, hq⟩
    have := (hj q).symm.trans_le hp
    linarith [h01 q]
  · rintro ⟨q, rfl⟩
    exact (le_add_of_nonneg_left (h01 q).1).trans_eq (hj q).symm
  · obtain ⟨q, rfl⟩ | ⟨q, hq⟩ := PLTopology.IsSum.exists_left_or_right h p
    swap
    · exact ⟨q, hq⟩
    have := hp.trans_eq (hi q)
    linarith [h01 q]

/-- The blob diagram on `[0, 1]` with the field `x` has exactly one blob, **the whole interval**. -/
def IsWhole {S : SystemOfFields 1} (U : LocalRelations S K) (B : Fin 1 ↪ Blob (cubeManifold 1))
    (x : S.Field (cubeManifold 1)) (v : ∀ b : Blob (cubeManifold 1), S.Field b.ball →₀ K) : Prop :=
  Surjective (B 0).map ∧ U.IsDiagram .univ (entries B) x v

/-- In the union of two intervals with one blob each, the first blob is the first interval, and the
second blob is the second interval. -/
theorem exists_pairing_twoIntervals {S : SystemOfFields 1} {U : LocalRelations S K}
    {i j : cubeManifold 1 → twoIntervalsManifold}
    {f : U.blobComplex .univ ⊗ U.blobComplex .univ ⟶ U.blobComplex .univ} (hf : IsSumMap i j f)
    {B B' x v y u} (hx : IsWhole U B x v) (hy : IsWhole U B' y u) :
    ∃ (D : Fin 2 ↪ Blob twoIntervalsManifold) (z : _) (w : _),
      Set.range (D 0).map = Set.range i ∧ Set.range (D 1).map = Set.range j ∧
        pairing f rfl (U.chain .univ B x v) (U.chain .univ B' y u) = U.chain .univ D z w := by
  obtain ⟨D, z, w, -, ⟨hD, hD'⟩, e⟩ := hf.2 1 1 B B' x v y u hx.2 hy.2
  have key {b : Blob (cubeManifold 1)} (hb : Surjective b.map) {c : Blob twoIntervalsManifold}
      {k : cubeManifold 1 → twoIntervalsManifold} {P : b.ball.Homeo c.ball → Prop}
      (hc : ∃ e : b.ball.Homeo c.ball, c.map ∘ e = k ∘ b.map ∧ P e) :
      Set.range c.map = Set.range k := by
    obtain ⟨e, he, -⟩ := hc
    rw [← (EquivLike.surjective e).range_comp, he, hb.range_comp]
  exact ⟨D, z, w, key hx.1 (hD 0), key hy.1 (hD' 0), e⟩

/-- Over a field, the blob complex of **two intervals** has no homology in positive degrees. -/
theorem exactAt_twoIntervals {K : Type w} [Field K] {S : SystemOfFields 1} (U : LocalRelations S K)
    (c : S.Field twoIntervalsManifold.boundary) (m : ℕ) : (U.blobComplex {c}).ExactAt (m + 1) := by
  obtain ⟨i, j, h, -⟩ := PLManifoldSanity.exists_isSum
  have hI (a : S.Field (cubeManifold 1).boundary) := exactAt_of_isBall U (isBall_cubeManifold 1) {a}
  exact exactAt_of_isSum h hI hI c m

end PLBlob.PLBlobMapsSanity

end
