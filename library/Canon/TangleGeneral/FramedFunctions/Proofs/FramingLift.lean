import Canon.CobordismGeneral.FramedFunctions.Proofs.Tracking
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Deformation
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Values along tracked deformations, and paths back along them

A deformation of a family with fields is tracked by a move of the ambient space over the
parameters and the time when the members are the moved members of the family.  The value of the
field then runs along each point of the family continuously in the point and the time.  A path
beginning at a value read off the family, for instance the framing of a tangle, continues by
running back along the track and then along the old path.

## Main definitions and results

* `TangleGeneral.FramedFunctions.trackPath`: back along the track, then along the old path.
* `TangleGeneral.FramedFunctions.isMovedBy_of_isTrack`: tracked deformations move by their track.
* `TangleGeneral.FramedFunctions.continuous_trackedValue`: the values along the track are
  continuous.
-/

open CategoryTheory Simplicial Set Topology Canon Canon.Bordism
open CobordismLow.Tower (Deformation)
open CobordismLow.Generic (Move)
open CobordismLow.Opens (value)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.FramedFunctions

section Path

variable {Y : Type*} [TopologicalSpace Y]

/-- The path which runs back along `f` from the time `r` to the time zero and then along `γ`. -/
def trackPath (f γ : I → Y) (r t : I) : Y :=
  if (1 + r : ℝ) * t ≤ r then f (projIcc 0 1 zero_le_one (r - (1 + r) * t))
  else γ (projIcc 0 1 zero_le_one ((1 + r) * t - r))

omit [TopologicalSpace Y] in
/-- It begins at the time `r` of the track. -/
theorem trackPath_zero (f γ : I → Y) (r : I) : trackPath f γ r 0 = f r := by
  simp [trackPath, r.2.1]

omit [TopologicalSpace Y] in
/-- It ends as the old path. -/
theorem trackPath_one (f γ : I → Y) (r : I) : trackPath f γ r 1 = γ 1 := by
  simp [trackPath]

omit [TopologicalSpace Y] in
/-- Without track it is the old path. -/
theorem trackPath_of_zero {f γ : I → Y} (h : f 0 = γ 0) (t : I) : trackPath f γ 0 t = γ t := by
  rcases eq_or_lt_of_le t.2.1 with ht | ht
  · obtain rfl : t = 0 := Subtype.ext ht.symm
    simpa [trackPath] using h
  · have : ¬(t : ℝ) ≤ 0 := not_le.2 ht
    simp [trackPath, this]

/-- It is continuous in the two paths, the time of the track and the time. -/
theorem continuous_trackPath {X : Type*} [TopologicalSpace X] {f γ : X → I → Y} {r t : X → I}
    (hf : Continuous ↿f) (hγ : Continuous ↿γ) (hr : Continuous r) (ht : Continuous t)
    (h : ∀ x, f x 0 = γ x 0) : Continuous fun x ↦ trackPath (f x) (γ x) (r x) (t x) := by
  have hr' : Continuous fun x ↦ (r x : ℝ) := continuous_subtype_val.comp hr
  have ht' : Continuous fun x ↦ (t x : ℝ) := continuous_subtype_val.comp ht
  unfold trackPath
  refine Continuous.if_le
    (hf.comp (continuous_id.prodMk ((continuous_projIcc (h := zero_le_one' ℝ)).comp
      (hr'.sub ((continuous_const.add hr').mul ht')))))
    (hγ.comp (continuous_id.prodMk ((continuous_projIcc (h := zero_le_one' ℝ)).comp
      (((continuous_const.add hr').mul ht').sub hr'))))
    ((continuous_const.add hr').mul ht') hr' fun x hx ↦ ?_
  change f x (projIcc 0 1 zero_le_one _) = γ x (projIcc 0 1 zero_le_one _)
  simp [hx, h x]

end Path

/-- The product of a simplex and an interval is the image of a simplex. -/
theorem exists_surjective_simplex_prod_interval (b : ℕ) :
    ∃ (L : ℕ) (φ : C(TopologicalSimplex L, TopologicalSimplex b × I)), Function.Surjective φ := by
  obtain ⟨L, u, -, hu⟩ := CobordismLow.Generic.exists_surjective_simplex_prod b 1 one_pos
  refine ⟨L, ⟨fun t ↦ ((u t).1, projIcc 0 1 zero_le_one ((u t).2 0)), by fun_prop⟩, fun q ↦ ?_⟩
  obtain ⟨t, ht⟩ := hu q.1 (fun _ ↦ (q.2 : ℝ)) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg q.2.2.1]
    exact q.2.2.2)
  exact ⟨t, by simp [ht]⟩

/-- A surjection of a compact space times the identity, restricted over a set, is a quotient
map. -/
theorem isQuotientMap_restrictPreimage {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace Y] [T2Space Z] {φ : Y → Z} (hφ : Continuous φ)
    (hs : Function.Surjective φ) (S : Set (X × Z)) :
    IsQuotientMap (S.restrictPreimage (Prod.map id φ)) :=
  (((Homeomorph.refl X).isProperMap.prodMap hφ.isProperMap).isClosedMap.restrictPreimage
    S).isQuotientMap (continuous_id.prodMap hφ).restrictPreimage
    (Function.surjective_id.prodMap hs |>.restrictPreimage S)

variable {n m N : ℕ} {k : Fin n → ℕ} {D : FieldType n} {b : SimplexCategory}
  {x y : StructuredFamily (fieldStructure D) m k b}

/-- The point before a move at a time. -/
def oldPoint (Φ : Move n N (TopologicalSimplex b.len × I)) (e : Ambient n)
    (s : TopologicalSimplex b.len) (r : I) : Point n b.len :=
  ((Φ.homeo.symm (e, (s, r))).1, s)

variable (G : Deformation x y) (Φ : Move n N (TopologicalSimplex b.len × I))

/-- The members of the deformation are the moved members of the family. -/
def IsMovedBy : Prop :=
  ∀ s r e, (e, stdSimplex.vertex 0) ∈ (G.member s r).family.total ↔
    oldPoint Φ e s r ∈ x.family.total

variable {G Φ}

/-- Along a tracked deformation the members are the moved members. -/
theorem isMovedBy_of_isTrack {U : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len)}
    (h : CobordismGeneral.FramedFunctions.IsTrack G Φ U) : IsMovedBy G Φ := fun s r e ↦ by
  change e ∈ fibre (G.member s r).family.total _ ↔
    (Φ.homeo.symm (e, (s, r))).1 ∈ fibre x.family.total s
  simp only [CobordismGeneral.FramedFunctions.fibre_total_eq_iUnion, mem_iUnion, h.fibre_part,
    mem_image]
  refine exists_congr fun β ↦ ⟨?_, fun he ↦ ⟨_, he, ?_⟩⟩
  · rintro ⟨e₀, he₀, rfl⟩
    rwa [show (CobordismGeneral.FramedFunctions.trackMap Φ s r e₀, (s, r)) =
      Φ.homeo (e₀, (s, r)) from rfl, Homeomorph.symm_apply_apply]
  · exact congrArg Prod.fst (Φ.homeo.apply_symm_apply (e, (s, r)))

variable (hG : IsMovedBy G Φ)

include hG

/-- A moved point of the family lies in the member. -/
theorem IsMovedBy.apply_mem (p : x.family.total) (r : I) :
    ((Φ.apply (p.1.1, (p.1.2, r))).1, stdSimplex.vertex 0) ∈
      (G.member p.1.2 r).family.total := by
  refine (hG _ _ _).2 ?_
  rw [oldPoint, show ((Φ.apply (p.1.1, (p.1.2, r))).1, (p.1.2, r)) =
    Φ.homeo (p.1.1, (p.1.2, r)) from rfl, Homeomorph.symm_apply_apply]
  exact p.2

omit hG in
/-- The value of the member at a moved point of the family. -/
def trackedValue (hG : IsMovedBy G Φ) (p : x.family.total) (r : I) : D.Value :=
  value (G.member p.1.2 r) ⟨_, hG.apply_mem p r⟩

/-- **The values along the track are continuous** in the point and the time. -/
theorem continuous_trackedValue : Continuous ↿(trackedValue hG) := by
  obtain ⟨L, φ, hφ⟩ := exists_surjective_simplex_prod_interval b.len
  let u : C(TopologicalSimplex (⦋L⦌ : SimplexCategory).len, TopologicalSimplex b.len) :=
    (ContinuousMap.mk Prod.fst continuous_fst).comp φ
  let r : C(TopologicalSimplex (⦋L⦌ : SimplexCategory).len, I) :=
    (ContinuousMap.mk Prod.snd continuous_snd).comp φ
  let S : Set (Ambient n × (TopologicalSimplex b.len × I)) :=
    {q | (q.1, q.2.1) ∈ x.family.total}
  let split : x.family.total × I → S := fun q ↦ ⟨(q.1.1.1, (q.1.1.2, q.2)), q.1.2⟩
  have hsplit : Continuous split := by fun_prop
  let f : S → D.Value := fun q ↦ trackedValue hG ⟨(q.1.1, q.1.2.1), q.2⟩ q.1.2.2
  suffices hf : Continuous f from hf.comp hsplit
  rw [(isQuotientMap_restrictPreimage (X := Ambient n) φ.continuous hφ S).continuous_iff]
  have hmem : ∀ q : Prod.map (id : Ambient n → Ambient n) φ ⁻¹' S,
      ((Φ.apply (q.1.1, φ q.1.2)).1, q.1.2) ∈ (G.family ⦋L⦌ u r).family.total := fun q ↦
    ((G.sameFieldMember_member u r q.1.2).1.mem_total_iff _).2
      (hG.apply_mem ⟨(q.1.1, (φ q.1.2).1), q.2⟩ (φ q.1.2).2)
  have hc : Continuous fun q : Prod.map (id : Ambient n → Ambient n) φ ⁻¹' S ↦
      value (G.family ⦋L⦌ u r) ⟨_, hmem q⟩ :=
    ((G.family ⦋L⦌ u r).str : TangentField D _).continuous_value.comp
      (((continuous_fst.comp (Φ.homeo.continuous.comp
        ((continuous_id.prodMap φ.continuous).comp continuous_subtype_val))).prodMk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  exact hc.congr fun q ↦ (G.sameFieldMember_member u r q.1.2).2 _ (hmem q)
    (hG.apply_mem ⟨(q.1.1, (φ q.1.2).1), q.2⟩ (φ q.1.2).2)

/-- At time zero the values along the track are those of the family. -/
theorem trackedValue_zero (h0 : ∀ e s, Φ.change (e, (s, 0)) = 0) (p : x.family.total) :
    trackedValue hG p 0 = value x p := by
  have he : (Φ.apply (p.1.1, (p.1.2, 0))).1 = p.1.1 := by simp [Move.apply, h0]
  have h := G.sameFieldMember_member (ContinuousMap.id _) (ContinuousMap.const _ 0) p.1.2
  rw [G.start _ _ fun _ ↦ rfl] at h
  refine (h.2 _ ?_ (hG.apply_mem p 0)).symm.trans ?_
  · rw [he]
    exact p.2
  · exact TangentField.value_congr (D := D) x.str (p := (_, _)) (q := p.1) (Prod.ext he rfl) _ _

end TangleGeneral.FramedFunctions
