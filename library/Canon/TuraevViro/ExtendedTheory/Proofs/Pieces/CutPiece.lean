/-
Pieces beside surfaces cut through loops.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.SteppedCircle
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.ValueEquiv
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PiecePants
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.SpineSamePoints

/-!
# Pieces beside surfaces cut through loops

A marked curve is stepped along loops when its vertices are the division points of the loops in
`N` equal steps, numbered from loop to loop, and its edges are parametrised by the loops.  The
stepped circle is so, and so are sums and reversals of such curves.  The surface of a piece
between such curves agrees on the circles with every surface cut through the loops, so a
triangulated identity class between them identifies their spaces.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.MarkedCurve.IsSteppedAlong`: curves stepped along loops.

## Main results

* `MarkedCurve.IsSteppedAlong.append`, `MarkedCurve.IsSteppedAlong.reverse`: sums and reversals.
* `isSteppedAlong_pants`: the three circles of the bent pair of pants.
* `MarkedCurve.IsSteppedAlong.exists_step`, `MarkedCurve.IsSteppedAlong.isCirclePoint_map`: the
  points of stepped curves.
* `Piece.agreeOnCircles_of_cutThrough`: a piece and a surface cut through the loops agree on the
  circles.
* `Piece.nonempty_triangulation_cutThrough`, `Piece.bijective_rangeValue_cutThrough`: **the space
  of a piece is that of a cut surface**.
* `Piece.rangeValue_value`: the value of a class read on cut surfaces.
-/

universe w v u

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Surfaces AbstractSimplicialComplex
open scoped Manifold ContDiff Fin.NatCast

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

namespace MarkedCurve

variable {M M' : BordismB.ClosedOrientedManifold 1} {n m N : ℕ}

/-- The vertices of the curve are the division points of the loops in `N` steps each, numbered
from loop to loop, and its edges are parametrised by the loops. -/
def IsSteppedAlong (A : MarkedCurve M) (ℓ : Fin n → ℝ → M.carrier) (N : ℕ) : Prop :=
  ∃ h : n * N = A.triangulation.numVertices, ∀ j (a : ℕ) (ha : a < N),
    IsParametrisedEdge A.triangulation (Fin.cast h (finProdFinEquiv (j, ⟨a, ha⟩)))
      (Fin.cast h (finProdFinEquiv (j, ⟨(a + 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt ha)⟩)))
      fun s => ℓ j ((a + s) / N)

/-- A reversed curve is stepped along the same loops. -/
theorem IsSteppedAlong.reverse {A : MarkedCurve M} {ℓ : Fin n → ℝ → M.carrier}
    (h : A.IsSteppedAlong ℓ N) : A.reverse.IsSteppedAlong ℓ N :=
  h

/-- The coordinates of a point of an edge along a map of the vertices. -/
theorem single_add_single_comp {p q : ℕ} {f : Fin p → Fin q} (hf : Function.Injective f)
    (v w : Fin p) (s : ℝ) (u : Fin p) :
    (Pi.single (f v) (1 - s) + Pi.single (f w) s : Fin q → ℝ) (f u) =
      (Pi.single v (1 - s) + Pi.single w s : Fin p → ℝ) u := by
  simp [Pi.single_apply, hf.eq_iff]

/-- The point of an edge with given parameter is a point of the triangulation. -/
theorem single_add_single_mem {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {v w : Fin T.numVertices} (hf : {v, w} ∈ T.faces) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (Pi.single v (1 - s) + Pi.single w s : Fin T.numVertices → ℝ) ∈
      T.complex.stdRealization := by
  refine closedFace_subset_realization T.complex hf ⟨⟨fun u => ?_, ?_⟩, fun u hu => ?_⟩
  · simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> linarith [hs.1, hs.2]
  · simp [Finset.sum_add_distrib]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    simp [hu.1, hu.2]

variable {A : MarkedCurve M} {B : MarkedCurve M'} {ℓ : Fin n → ℝ → M.carrier}
  {ℓ' : Fin m → ℝ → M'.carrier} {L : Fin (n + m) → ℝ → (M.sum M').carrier}

/-- **A sum of stepped curves is stepped along the loops of both.** -/
theorem IsSteppedAlong.append (hA : A.IsSteppedAlong ℓ N) (hB : B.IsSteppedAlong ℓ' N)
    (hl : ∀ i t, L (Fin.castAdd m i) t = Sum.inl (ℓ i t))
    (hr : ∀ i t, L (Fin.natAdd n i) t = Sum.inr (ℓ' i t)) :
    (A.sum B).IsSteppedAlong L N := by
  classical
  obtain ⟨hA₀, hA⟩ := hA
  obtain ⟨hB₀, hB⟩ := hB
  have h : (n + m) * N = (A.sum B).triangulation.numVertices :=
    (Nat.add_mul n m N).trans (congrArg₂ (· + ·) hA₀ hB₀)
  refine ⟨h, fun j a ha => ?_⟩
  induction j using Fin.addCases with
  | left j =>
    have e : ∀ b : Fin N, Fin.cast h (finProdFinEquiv (Fin.castAdd m j, b)) =
        inlV (T₂ := B.triangulation) (Fin.cast hA₀ (finProdFinEquiv (j, b))) := fun b => Fin.ext (by
      simp [inlV])
    obtain ⟨hne, hf, hpt⟩ := hA j a ha
    refine ⟨fun he => hne (strictMono_inlV.injective ((e _).symm.trans (he.trans (e _)))), ?_,
      fun s hs hy => ?_⟩
    · rw [e, e]
      have h' := (image_inlV_mem (T₂ := B.triangulation)).2 hf
      simp only [Finset.image_insert, Finset.image_singleton] at h'
      exact h' 
    · refine (sum_apply_inlV ⟨_, single_add_single_mem _ hf hs⟩ ⟨_, hy⟩ fun u => ?_).trans ?_
      · show (Pi.single _ (1 - s) + Pi.single _ s :
          Fin (A.sum B).triangulation.numVertices → ℝ) _ = _
        rw [e, e]
        exact single_add_single_comp strictMono_inlV.injective _ _ s u
      · exact (congrArg Sum.inl (hpt s hs _)).trans (hl j _).symm
  | right j =>
    have e : ∀ b : Fin N, Fin.cast h (finProdFinEquiv (Fin.natAdd n j, b)) =
        inrV (T₁ := A.triangulation) (Fin.cast hB₀ (finProdFinEquiv (j, b))) := fun b => Fin.ext (by
      simp [inrV, ← hA₀, Nat.mul_add]
      ring)
    obtain ⟨hne, hf, hpt⟩ := hB j a ha
    refine ⟨fun he => hne (strictMono_inrV.injective ((e _).symm.trans (he.trans (e _)))), ?_,
      fun s hs hy => ?_⟩
    · rw [e, e]
      have h' := (image_inrV_mem (T₁ := A.triangulation)).2 hf
      simp only [Finset.image_insert, Finset.image_singleton] at h'
      exact h' 
    · refine (sum_apply_inrV ⟨_, single_add_single_mem _ hf hs⟩ ⟨_, hy⟩ fun u => ?_).trans ?_
      · show (Pi.single _ (1 - s) + Pi.single _ s :
          Fin (A.sum B).triangulation.numVertices → ℝ) _ = _
        rw [e, e]
        exact single_add_single_comp strictMono_inrV.injective _ _ s u
      · exact (congrArg Sum.inr (hpt s hs _)).trans (hr j _).symm

/-- Every point of a stepped curve is on a step, at the parameter of its loop. -/
theorem IsSteppedAlong.exists_step (hA : A.IsSteppedAlong ℓ N)
    (h : n * N = A.triangulation.numVertices) (hℓ : IsCircleLoops ℓ) (hN : 0 < N)
    (y : A.triangulation.complex.stdRealization) :
    ∃ j a, ∃ ha : a < N, ∃ s ∈ Icc (0 : ℝ) 1,
      (y : Fin A.triangulation.numVertices → ℝ) =
        Pi.single (Fin.cast h (finProdFinEquiv (j, ⟨a, ha⟩))) (1 - s) +
          Pi.single (Fin.cast h (finProdFinEquiv (j, ⟨(a + 1) % N,
            Nat.mod_lt _ (Nat.zero_lt_of_lt ha)⟩))) s ∧
      A.triangulation.toHomeomorph y = ℓ j ((a + s) / N) := by
  obtain ⟨_, hA⟩ := hA
  obtain ⟨j, t, ht, hjt⟩ := hℓ.exists_eq (A.triangulation.toHomeomorph y)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨a, ha, hs⟩ : ∃ a, a < N ∧ t * N - (a : ℝ) ∈ Icc (0 : ℝ) 1 := by
    have h0 : 0 ≤ t * N := mul_nonneg ht.1 hN'.le
    have h1 : t * N ≤ N := mul_le_of_le_one_left hN'.le ht.2
    by_cases h : ⌊t * N⌋₊ < N
    · exact ⟨_, h, by linarith [Nat.floor_le h0], by linarith [Nat.lt_floor_add_one (t * N)]⟩
    · have h2 : t * N = N := le_antisymm h1
        ((Nat.cast_le.2 (not_lt.1 h)).trans (Nat.floor_le h0))
      refine ⟨N - 1, by omega, ?_, ?_⟩ <;>
        simp [h2, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hN.ne')]
  set s := t * N - (a : ℝ) with hsdef
  have hts : ((a : ℝ) + s) / N = t := by
    rw [hsdef, add_sub_cancel, mul_div_cancel_right₀ _ hN'.ne']
  obtain ⟨-, hf, hpt⟩ := hA j a ha
  have hy := single_add_single_mem _ hf hs
  obtain rfl : y = ⟨_, hy⟩ := A.triangulation.toHomeomorph.injective
    (hjt.symm.trans ((congrArg (ℓ j) hts).symm.trans (hpt s hs hy).symm))
  exact ⟨j, a, ha, s, hs, rfl, hpt s hs hy⟩

/-- **The points of a stepped curve are points of the circles of a surface cut through the
loops.** -/
theorem IsSteppedAlong.isCirclePoint_map {k₀ : ℕ}
    {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) M} {γ : Fin k₀ → ℝ → S.carrier}
    {κ : Type} {q : κ → M.carrier} {U : SurfaceTriangulation false S q}
    {φ : Fin (n * N) → Fin U.triangulation.numVertices}
    {v : Fin k₀ → ℕ → Fin U.triangulation.numVertices} (hA : A.IsSteppedAlong ℓ N)
    (h : n * N = A.triangulation.numVertices) (hℓ : IsCircleLoops ℓ) (hN : 0 < N)
    (hcut : IsCutThrough U ℓ γ N φ v) (y : A.triangulation.complex.stdRealization) :
    U.IsCirclePoint (stdSimplex.map (fun u => φ (Fin.cast h.symm u))
        ⟨y, A.triangulation.complex.realization_subset_stdSimplex y.2⟩)
      (A.triangulation.toHomeomorph y) := by
  classical
  obtain ⟨j, a, ha, s, hs, hy, hpt⟩ := hA.exists_step h hℓ hN y
  obtain ⟨-, hf', hpt'⟩ := hcut.circle j a ha
  have hmap : (stdSimplex.map (fun u => φ (Fin.cast h.symm u))
      ⟨y, A.triangulation.complex.realization_subset_stdSimplex y.2⟩ :
        Fin U.triangulation.numVertices → ℝ) =
      Pi.single (φ (finProdFinEquiv (j, ⟨a, ha⟩))) (1 - s) +
        Pi.single (φ (finProdFinEquiv (j, ⟨(a + 1) % N,
          Nat.mod_lt _ (Nat.zero_lt_of_lt ha)⟩))) s := by
    rw [stdSimplex.map_coe]
    refine (congrArg _ hy).trans ((map_add (FunOnFinite.linearMap ℝ ℝ _) _ _).trans ?_)
    simp [FunOnFinite.linearMap_piSingle]
  refine ⟨hmap.symm ▸ single_add_single_mem _ hf' hs, ?_⟩
  refine (congrArg _ (Subtype.ext hmap)).trans
    ((hpt' s hs (single_add_single_mem _ hf' hs)).trans ?_)
  show S.outCollar (_, ℓ j (((a : ℝ) + s) / N)) = _
  rw [hpt]

end MarkedCurve

/-- **The stepped circle is stepped along `t ↦ exp (2π t)`.** -/
theorem isSteppedAlong_steppedCircle {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    (steppedCircle N hN).IsSteppedAlong (fun (_ : Fin 1) t => Circle.exp (2 * Real.pi * t)) N := by
  have h : 1 * N = (steppedCircle N hN).triangulation.numVertices := one_mul N
  refine ⟨h, fun j a ha => ?_⟩
  have e : ∀ b : Fin N, Fin.cast h (finProdFinEquiv (j, b)) = b := fun b => Fin.ext (by
    simp [Fin.fin_one_eq_zero j])
  rw [e, e]
  have hsucc : (⟨(a + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) = ⟨a, ha⟩ + 1 :=
    Fin.ext (by simp [Fin.val_add])
  rw [hsucc]
  refine ⟨fun h => ?_, (mem_steppedCircle_faces hN).2 ⟨Finset.insert_nonempty _ _, ⟨a, ha⟩,
    subset_rfl⟩, fun s hs hy => steppedCircle_apply hN ⟨a, ha⟩ hs hy⟩
  have h1 : ((⟨a, ha⟩ : Fin N) : ℕ) = ((⟨a, ha⟩ : Fin N) + 1 : Fin N).val := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < N by omega)] at h1
  simp only at h1
  rcases Nat.lt_or_ge (a + 1) N with h2 | h2
  · rw [Nat.mod_eq_of_lt h2] at h1; omega
  · rw [show a + 1 = N by omega, Nat.mod_self] at h1; omega

/-- **The circles of the bent pair of pants are stepped along its loops.** -/
theorem isSteppedAlong_pants {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    ((steppedCircle N hN).sum
      ((steppedCircle N hN).sum (steppedCircle N hN)).reverse).IsSteppedAlong pantsLoops N := by
  have h := isSteppedAlong_steppedCircle hN
  have h2 : ((steppedCircle N hN).sum (steppedCircle N hN)).reverse.IsSteppedAlong
      (![fun t => Sum.inl (Circle.exp (2 * Real.pi * t)),
        fun t => Sum.inr (Circle.exp (2 * Real.pi * t))] :
          Fin (1 + 1) → ℝ → (circle.sum circle).reverse.carrier) N :=
    (MarkedCurve.IsSteppedAlong.append (L := (![fun t => Sum.inl (Circle.exp (2 * Real.pi * t)),
        fun t => Sum.inr (Circle.exp (2 * Real.pi * t))] :
          Fin (1 + 1) → ℝ → (circle.sum circle).carrier))
      h h (fun i t => by fin_cases i; rfl) (fun i t => by fin_cases i; rfl)).reverse
  exact MarkedCurve.IsSteppedAlong.append (n := 1) (m := 1 + 1) h h2
    (fun i t => by fin_cases i; rfl) (fun i t => by fin_cases i <;> rfl)

namespace Piece

variable {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {f : BordismB M N} (P : Piece A B f) {n k₀ N₀ : ℕ} {ℓ : Fin n → ℝ → (N.sum M.reverse).carrier}
  {γ : Fin k₀ → ℝ → f.bendIn.carrier}
  {U : SurfaceTriangulation false f.bendIn (B.sum A.reverse).point}
  {φ : Fin (n * N₀) → Fin U.triangulation.numVertices}
  {v : Fin k₀ → ℕ → Fin U.triangulation.numVertices}

/-- **The surface of a piece agrees on the circles with every surface cut through loops along
which its curves are stepped.** -/
theorem agreeOnCircles_of_cutThrough (hℓ : IsCircleLoops ℓ) (hN : 0 < N₀)
    (hB : (B.sum A.reverse).IsSteppedAlong ℓ N₀) (hcut : IsCutThrough U ℓ γ N₀ φ v) :
    P.surface.AgreeOnCircles U := by
  obtain ⟨h, -⟩ := id hB
  exact P.agreeOnCircles_of_points (κ := fun u => φ (Fin.cast h.symm u))
    (fun a b hab => hcut.strictMono hab) (hB.isCirclePoint_map h hℓ hN hcut)

variable (hℓ : IsCircleLoops ℓ) (hN : 0 < N₀) (hB : (B.sum A.reverse).IsSteppedAlong ℓ N₀)
  (hcut : IsCutThrough U ℓ γ N₀ φ v)

include hℓ hN hB hcut in
/-- A cobordism of the bent surface has triangulations from a piece to a cut surface and back. -/
theorem nonempty_triangulation_cutThrough (W : TwoBordism f.bendIn f.bendIn) (hU : U.IsChordFree) :
    Nonempty (CobordismTriangulation W P.surface U) ∧
      Nonempty (CobordismTriangulation W U P.surface) :=
  ⟨nonempty_cobordismTriangulation W (P.agreeOnCircles_of_cutThrough hℓ hN hB hcut)
      P.isChordFree_surface.haveNoCommonChord,
    nonempty_cobordismTriangulation W (P.agreeOnCircles_of_cutThrough hℓ hN hB hcut).symm
      hU.haveNoCommonChord⟩

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- **A triangulated identity class from a piece to a chord-free surface identifies the spaces.** -/
theorem bijective_rangeValue_cutThrough (hU : U.IsChordFree) (hD₀ : D.1 ≠ 0)
    {E : TwoBordism f.bendIn f.bendIn}
    (hE : TwoBordism.Class.mk E = TwoBordism.Class.id f.bendIn)
    (K : CobordismTriangulation E P.surface U) (Z : B.Letter ⊕ A.Letter → Center C) :
    Bijective (ShortProofs.TuraevViro.rangeValue k r D K Z) :=
  ShortProofs.TuraevViro.bijective_rangeValue_cylinder k r D hD₀
    (fun L => projector_comp_map k L.relative Z r D hD₀)
    (fun hW _ L => projector_comp_map_identity k r D hD₀ hW L Z) hE P.isChordFree_surface hU K

/-- **The value of a class read on other surfaces.**  With identity classes from two pieces to
surfaces, the value of a class is carried to the state sum of every cobordism of it, bent. -/
theorem rangeValue_value (hD₀ : D.1 ≠ 0) {g : BordismB M N} (Q : Piece A B g)
    {U' : SurfaceTriangulation false g.bendIn (B.sum A.reverse).point}
    {E : TwoBordism f.bendIn f.bendIn}
    (hE : TwoBordism.Class.mk E = TwoBordism.Class.id f.bendIn)
    (K₁ : CobordismTriangulation E P.surface U) {E' : TwoBordism g.bendIn g.bendIn}
    (hE' : TwoBordism.Class.mk E' = TwoBordism.Class.id g.bendIn)
    (K₂ : CobordismTriangulation E' Q.surface U') {V : TwoBordism f g}
    (K : CobordismTriangulation (ShortProofs.TuraevViro.bendTwo V) U U')
    (Y : B.Letter → Center C) (X : A.Letter → Center C) (x : P.space k ⟨r.1, r.2.1⟩ Y X) :
    ShortProofs.TuraevViro.rangeValue k r D K₂ (Sum.elim Y X)
        (P.value k r D Q Y X (TwoBordism.Class.mk V) x) =
      ShortProofs.TuraevViro.rangeValue k r D K (Sum.elim Y X)
        (ShortProofs.TuraevViro.rangeValue k r D K₁ (Sum.elim Y X) x) := by
  obtain ⟨K''⟩ := nonempty_cobordismTriangulation (ShortProofs.TuraevViro.bendTwo V)
    (K₁.agreeOnCircles.trans K.agreeOnCircles) P.isChordFree_surface.haveNoCommonChord
  obtain ⟨K₀⟩ := P.nonempty_triangulation Q (ShortProofs.TuraevViro.bendTwo V)
  rw [value_eq_rangeValue k r D Y X hD₀ rfl rfl K₀]
  refine (LinearMap.congr_fun (ShortProofs.TuraevViro.rangeValue_comp k r D hD₀ K₀ K₂ K''
    (projector_comp_map k K₂.relative _ r D hD₀) ?_) x).trans
    (LinearMap.congr_fun (ShortProofs.TuraevViro.rangeValue_comp k r D hD₀ K₁ K K''
      (projector_comp_map k K.relative _ r D hD₀) ?_) x).symm
  · rw [hE']
    exact (TwoBordism.Class.isVComp_id _).1
  · rw [hE]
    exact (TwoBordism.Class.isVComp_id _).2

end Piece

end ShortProofs.TuraevViroExtended.Pieces

end
