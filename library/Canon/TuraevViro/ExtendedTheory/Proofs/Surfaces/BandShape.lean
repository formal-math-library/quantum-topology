/-
The plan of a band from the order of its vertices alone.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.LadderShape
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandSteps

/-!
# The shape of the band of a circle

The band of a circle takes the plan of its shape.  The shape is the same when the curve becomes a
part of a larger one by an increasing map that keeps the successor.

## Main definitions

* `TuraevViro.Surfaces.bandShape`, `TuraevViro.Surfaces.bandOrder`: the shape and the numbering.

## Main results

* `TuraevViro.Surfaces.bandShape_map`, `TuraevViro.Surfaces.bandOrder_map`: **naturality**.
* `TuraevViro.Surfaces.IsBanded.exists_isBandClosure_shape`: one more band, with that plan.
-/

open PreAbstractSimplicialComplex StringNet Function TuraevViro.Excision

noncomputable section

namespace TuraevViro.Surfaces

variable {n N N' : ℕ} {J ι : Type} (nxt : Equiv.Perm (Fin N)) (a : Fin N)

/-- The vertices of a circle, backwards and forwards, are as many as its period. -/
theorem ncard_range_iterate (f : Equiv.Perm (Fin N)) :
    (Set.range fun l => (⇑f)^[l] a).ncard = minimalPeriod (⇑f) a := by
  have hp : a ∈ periodicPts (⇑f) := f.injective.mem_periodicPts a
  have e : (Set.range fun l => (⇑f)^[l] a) =
      (fun l => (⇑f)^[l] a) '' Set.Iio (minimalPeriod (⇑f) a) := by
    refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
    rintro _ ⟨l, rfl⟩
    exact ⟨l % minimalPeriod (⇑f) a, Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hp),
      iterate_mod_minimalPeriod_eq⟩
  have hinj : Set.InjOn (fun l => (⇑f)^[l] a) (Set.Iio (minimalPeriod (⇑f) a)) :=
    fun i hi j hj h => (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).1 h
  rw [e, hinj.ncard_image, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]

/-- The band of a circle has twice as many vertices as sides. -/
theorem ncard_bandVertices :
    (Set.range (bandX nxt a) ∪ Set.range (bandY nxt a)).ncard =
      minimalPeriod (⇑nxt) a + minimalPeriod (⇑nxt) a := by
  have hX : Set.range (bandX nxt a) = Fin.natAdd N '' Set.range fun l => (⇑nxt)^[l] a := by
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨l, rfl⟩
      refine ⟨(⇑nxt.symm)^[l] a, ?_, rfl⟩
      obtain ⟨hp, -, hback⟩ := period_spec nxt a
      refine ⟨minimalPeriod (⇑nxt) a - l % minimalPeriod (⇑nxt) a, ?_⟩
      show (⇑nxt)^[_] a = _
      rw [iterate_sub nxt a (Nat.mod_lt _ hp).le]
      exact IsPeriodicPt.iterate_mod_apply hback l
    · rintro ⟨_, ⟨l, rfl⟩, rfl⟩
      obtain ⟨hp, -, -⟩ := period_spec nxt a
      refine ⟨minimalPeriod (⇑nxt) a - l % minimalPeriod (⇑nxt) a, congrArg (Fin.natAdd N) ?_⟩
      have := iterate_sub nxt a (Nat.sub_le (minimalPeriod (⇑nxt) a)
        (l % minimalPeriod (⇑nxt) a))
      rw [Nat.sub_sub_self (Nat.mod_lt _ hp).le, iterate_mod_minimalPeriod_eq] at this
      exact this.symm
  have hY : Set.range (bandY nxt a) = Fin.castAdd N '' Set.range fun l => (⇑nxt)^[l] a :=
    (Set.range_comp (Fin.castAdd N) fun l => (⇑nxt)^[l] a :)
  rw [hX, hY, Set.ncard_union_eq, Set.ncard_image_of_injective _ (Fin.natAdd_injective _ _),
    Set.ncard_image_of_injective _ (Fin.castAdd_injective _ _), ncard_range_iterate]
  rw [Set.disjoint_left]
  rintro _ ⟨u, -, rfl⟩ ⟨w, -, h⟩
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- The band of a circle has a shape. -/
theorem exists_bandShape :
    ∃ (s : LadderShape) (o : Fin (s.period + s.period) → Fin (N + N)),
      IsShapeOf s (minimalPeriod (⇑nxt) a) (bandX nxt a) (bandY nxt a) (bandTurn nxt a) o :=
  exists_isShapeOf (period_spec nxt a).1 (congrArg (Fin.natAdd N) (period_spec nxt a).2.2)
    (congrArg (Fin.castAdd N) (period_spec nxt a).2.1) (ncard_bandVertices nxt a)

/-- **The shape of the band of the circle of a vertex.** -/
def bandShape : LadderShape :=
  (exists_bandShape nxt a).choose

/-- The numbering of the vertices of the band by its shape. -/
def bandOrder : Fin ((bandShape nxt a).period + (bandShape nxt a).period) → Fin (N + N) :=
  (exists_bandShape nxt a).choose_spec.choose

/-- It is the shape. -/
theorem isShapeOf_bandShape :
    IsShapeOf (bandShape nxt a) (minimalPeriod (⇑nxt) a) (bandX nxt a) (bandY nxt a)
      (bandTurn nxt a) (bandOrder nxt a) :=
  (exists_bandShape nxt a).choose_spec.choose_spec

variable {nxt a} {nxt' : Equiv.Perm (Fin N')} {φ : Fin N → Fin N'}

/-- A map of the vertices of two rims from one of the vertices of a circle. -/
def rimsMap (φ : Fin N → Fin N') : Fin (N + N) → Fin (N' + N') :=
  Fin.addCases (Fin.castAdd N' ∘ φ) (Fin.natAdd N' ∘ φ)

/-- It is increasing. -/
theorem strictMono_rimsMap (hφ : StrictMono φ) : StrictMono (rimsMap φ) := by
  intro u w h
  induction u using Fin.addCases with
  | left u => induction w using Fin.addCases with
    | left w =>
      simp only [rimsMap, Fin.addCases_left, comp_apply, Fin.lt_def, Fin.val_castAdd] at h ⊢
      exact hφ (Fin.lt_def.2 h)
    | right w =>
      simp only [rimsMap, Fin.addCases_left, Fin.addCases_right, comp_apply, Fin.lt_def,
        Fin.val_castAdd, Fin.val_natAdd] at h ⊢
      omega
  | right u => induction w using Fin.addCases with
    | left w =>
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at h
      omega
    | right w =>
      simp only [rimsMap, Fin.addCases_right, comp_apply, Fin.lt_def, Fin.val_natAdd] at h ⊢
      have : φ u < φ w := hφ (Fin.lt_def.2 (by omega))
      have := Fin.lt_def.1 this
      omega

/-- The band of a larger curve at a circle of a part has the same shape. -/
theorem isShapeOf_map (hφ : StrictMono φ) (hnxt : ∀ u, φ (nxt u) = nxt' (φ u)) :
    IsShapeOf (bandShape nxt a) (minimalPeriod (⇑nxt') (φ a)) (bandX nxt' (φ a))
      (bandY nxt' (φ a)) (bandTurn nxt' (φ a)) (rimsMap φ ∘ bandOrder nxt a) := by
  have hs : Semiconj φ ⇑nxt ⇑nxt' := hnxt
  have hs' : Semiconj φ ⇑nxt.symm ⇑nxt'.symm := fun u =>
    nxt'.injective ((hnxt _).symm.trans (by simp))
  have hp : minimalPeriod (⇑nxt') (φ a) = minimalPeriod (⇑nxt) a :=
    minimalPeriod_eq_minimalPeriod_iff.2 fun l => by
      show (⇑nxt')^[l] (φ a) = φ a ↔ (⇑nxt)^[l] a = a
      rw [← (hs.iterate_right l).eq, hφ.injective.eq_iff]
  have hX : bandX nxt' (φ a) = rimsMap φ ∘ bandX nxt a := funext fun l => by
    simp only [bandX, rimsMap, comp_apply, Fin.addCases_right]
    rw [(hs'.iterate_right l).eq]
  have hY : bandY nxt' (φ a) = rimsMap φ ∘ bandY nxt a := funext fun l => by
    simp only [bandY, rimsMap, comp_apply, Fin.addCases_left]
    rw [(hs.iterate_right l).eq]
  have hT : bandTurn nxt' (φ a) = bandTurn nxt a := funext fun l => by
    simp only [bandTurn, ← (hs'.iterate_right _).eq, hφ.lt_iff_lt]
  rw [hp, hX, hY, hT]
  exact (isShapeOf_bandShape nxt a).map (strictMono_rimsMap hφ)

/-- **The shape is natural.** -/
theorem bandShape_map (hφ : StrictMono φ) (hnxt : ∀ u, φ (nxt u) = nxt' (φ u)) :
    bandShape nxt' (φ a) = bandShape nxt a :=
  (isShapeOf_bandShape nxt' (φ a)).eq (isShapeOf_map hφ hnxt)

/-- **The numbering is natural.** -/
theorem bandOrder_map (hφ : StrictMono φ) (hnxt : ∀ u, φ (nxt u) = nxt' (φ u))
    (i : Fin ((bandShape nxt' (φ a)).period + (bandShape nxt' (φ a)).period)) :
    bandOrder nxt' (φ a) i = rimsMap φ (bandOrder nxt a
      (Fin.cast (congrArg (fun s : LadderShape => s.period + s.period)
        (bandShape_map hφ hnxt)) i)) :=
  IsShapeOf.order_eq (isShapeOf_bandShape nxt' (φ a)) (isShapeOf_map hφ hnxt)
    (bandShape_map hφ hnxt) i

namespace IsBanded

variable {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K₀ : PreAbstractSimplicialComplex (Fin n)} {P₀ : Set (Fin 3 → Fin n)} {gA gR : Fin N → Fin n}
  {col : Fin N → J} {nxt : Equiv.Perm (Fin N)}

/-- **One more band, with the plan of the shape of its circle.** -/
theorem exists_isBandClosure_shape (h : IsBanded K P K₀ P₀ gA gR col nxt) {S : Set J}
    {v : ι → Fin n} {mk : J → Fin N} (hmk : ∀ j, col (mk j) = j) {j₀ : J} (hj₀ : j₀ ∉ S)
    (U : DiscClosure (bandComplex K K₀ gA gR col S) (bandOrientation K P K₀ gA gR col S)
      (bandMarked v gA gR mk S))
    {K' : PreAbstractSimplicialComplex (Fin n)} {P' : Set (Fin 3 → Fin n)} {ι' : Type}
    {v' : ι' → Fin n} (hK' : K' = bandComplex K K₀ gA gR col (insert j₀ S))
    (hP' : P' = bandOrientation K P K₀ gA gR col (insert j₀ S))
    (U' : DiscClosure K' P' v') (jD : ι' → ι ⊕ {j : J // j ∉ S} × Bool)
    (hjD : Injective jD) (hv' : ∀ k, v' k = bandMarked v gA gR mk S (jD k))
    (hrange : ∀ x, x ∈ Set.range jD ↔
      x ≠ Sum.inr (⟨j₀, hj₀⟩, true) ∧ x ≠ Sum.inr (⟨j₀, hj₀⟩, false)) :
    ∃ (emb : (bandShape nxt (mk j₀)).Side → K'.Dart)
      (tri : Fin (bandShape nxt (mk j₀)).period ⊕ Fin (bandShape nxt (mk j₀)).period →
        K'.OrdTriangle) (c : K'.Dart),
      (∀ d, (emb d).1 = ((Fin.addCases gR gA : Fin (N + N) → Fin n) (bandOrder nxt (mk j₀) d.1.1),
        (Fin.addCases gR gA : Fin (N + N) → Fin n) (bandOrder nxt (mk j₀) d.1.2))) ∧
      c.1 = (gA (mk j₀), gR (mk j₀)) ∧
      IsBandClosure (bandShape nxt (mk j₀)).plan U U' (Sum.inr (⟨j₀, hj₀⟩, true))
        (Sum.inr (⟨j₀, hj₀⟩, false)) id jD emb tri c := by
  obtain ⟨L, Pl, hL, hnd, hall, -, hswap⟩ := exists_bandPlan nxt (mk j₀)
  obtain ⟨emb, tri, c, hemb, hc, -, hcl⟩ :=
    h.exists_isBandClosure hmk hj₀ hL hnd hall hswap U hK' hP' U' jD hjD hv' hrange
  obtain ⟨emb', tri', hemb', hcl'⟩ :=
    (isShapeOf_bandShape nxt (mk j₀)).exists_isBandClosure hL hall hcl hemb
  exact ⟨emb', tri', c, hemb', hc, hcl'⟩

end IsBanded

end TuraevViro.Surfaces

end
