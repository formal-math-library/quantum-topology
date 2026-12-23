/-
The joined rings and strands number the word, and the rings link to nothing among themselves.
-/
import Canon.Trisection.Proofs.ChainMail.Algebra.Numbered
import Canon.Trisection.Proofs.ChainMail.Picture.Presentation
import Canon.Trisection.Proofs.Evaluation.DotsMatrix
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedTransport

/-!
# The word on the joined rings and strands

A framed link whose components are numbered as those of a selection beside another is isotopic to
the join of the two selections when the framing numbers agree.  The meridians of a picture have
shadows without double points.  So the strands beside the rings of the picture of a level model
number the word, and the rings have linking matrix zero.

## Main results

* `HandleCalculus.ChainMail.isIsotopicVia_join_selectComponents`
* `HandleCalculus.ChainMail.linkingMatrix_rings_eq_zero`
* `HandleCalculus.ChainMail.exists_levelModel_numberedPicture`
-/

open Set Function
open scoped Manifold ContDiff Real
open Canon (ClosedOrientedManifold OrientedCombinatorialFourManifold SpatialFramedLink)
open Canon.CraneYetter Canon.Link Canon.SlicedTangle Canon.OrderedSimplicialComplex

noncomputable section

namespace HandleCalculus.ChainMail

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {m n : ℕ}

/-- Two selections of the components of one link with disjoint ranges lie apart. -/
theorem isApart_selectComponents {L : Canon.Link} {v w : Fin L.numComponents → ℝ → E}
    {hv : ∀ i, Canon.IsFraming (L.curve i) (v i)} {hw : ∀ i, Canon.IsFraming (L.curve i) (w i)}
    {f : Fin m ↪ Fin L.numComponents} {f' : Fin n ↪ Fin L.numComponents}
    (h : ∀ i j, f i ≠ f' j) :
    ((⟨L, w, hw⟩ : SpatialFramedLink).selectComponents f).IsApart
      ((⟨L, v, hv⟩ : SpatialFramedLink).selectComponents f') :=
  fun i j s u e => h i j (L.eq_imp (f i) (f' j) s u e).1

/-- A framed link is isotopic to two selections joined, the one with another framing of the same
numbers, by the numbering of its components. -/
theorem isIsotopicVia_join_selectComponents {L : Canon.Link}
    {v w : Fin L.numComponents → ℝ → E} {hv : ∀ i, Canon.IsFraming (L.curve i) (v i)}
    {hw : ∀ i, Canon.IsFraming (L.curve i) (w i)}
    (hfr : ∀ i, (⟨L, v, hv⟩ : SpatialFramedLink).framingNumber i =
      (⟨L, w, hw⟩ : SpatialFramedLink).framingNumber i)
    {f : Fin m ↪ Fin L.numComponents} {f' : Fin n ↪ Fin L.numComponents}
    (h : ((⟨L, w, hw⟩ : SpatialFramedLink).selectComponents f).IsApart
      ((⟨L, v, hv⟩ : SpatialFramedLink).selectComponents f'))
    (σ : Fin L.numComponents ≃ Fin (m + n)) (hl : ∀ i, σ (f i) = Fin.castAdd n i)
    (hr : ∀ j, σ (f' j) = Fin.natAdd m j) :
    (⟨L, v, hv⟩ : SpatialFramedLink).IsIsotopicVia
      (((⟨L, w, hw⟩ : SpatialFramedLink).selectComponents f).join
        ((⟨L, v, hv⟩ : SpatialFramedLink).selectComponents f') h) σ := by
  set J := ((⟨L, w, hw⟩ : SpatialFramedLink).selectComponents f).join
    ((⟨L, v, hv⟩ : SpatialFramedLink).selectComponents f') h
  have key : ∀ i, J.curve (σ i) = L.curve i ∧
      Canon.AreFramingsHomotopic (L.curve i) (v i) (J.framing (σ i)) := fun i => by
    obtain ⟨k, hk⟩ : ∃ k, σ i = k := ⟨_, rfl⟩
    induction k using Fin.addCases with
    | left a =>
      obtain rfl : i = f a := σ.injective (hk.trans (hl a).symm)
      rw [hl a]
      have e : J.framing (Fin.castAdd n a) = w (f a) := Fin.append_left ..
      exact ⟨Fin.append_left .., e ▸
        SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq hv hw (f a) (hfr (f a))⟩
    | right b =>
      obtain rfl : i = f' b := σ.injective (hk.trans (hr b).symm)
      rw [hr b]
      have e : J.framing (Fin.natAdd m b) = v (f' b) := Fin.append_right ..
      exact ⟨Fin.append_right .., e ▸ (hv (f' b)).homotopic_refl⟩
  refine ⟨.refl, fun _ => .id, fun i t => (congrFun (key i).1 t).symm, fun i => ?_⟩
  show Canon.AreFramingsHomotopic (fun t => J.curve (σ i) t) _ fun t => J.framing (σ i) t
  simpa [Canon.AmbientIsotopy.refl, Canon.CircleReparam.id, (key i).1] using (key i).2

variable {V : Type} [DecidableEq V] [Fintype V] {W : OrientedCombinatorialFourManifold V}

/-- **The rings have linking matrix zero**: their shadows are apart ellipses. -/
theorem linkingMatrix_rings_eq_zero {B : W.Simplex 4 → BlockArcs} {K : Canon.Link}
    {tube : Fin K.numComponents → ℝ × ℂ → E} {ring : W.Simplex 3 → Fin K.numComponents}
    {comp : (W.Simplex 3 × Bool) × Fin 4 → Fin K.numComponents}
    (T : IsPicturedTubes (blockRow W) (capRow W) strandUp (simplexPlace W) B (fingerSide W) K
      tube ring comp) (himm : ∀ i t, deriv (K.shadow i) t ≠ 0) (e₃ : Fin n ≃ W.Simplex 3) :
    ((K.blackboard himm).selectComponents
      (e₃.toEmbedding.trans ⟨ring, T.injective_ring⟩)).linkingMatrix = 0 := by
  set F := (K.blackboard himm).selectComponents (e₃.toEmbedding.trans ⟨ring, T.injective_ring⟩)
  have hcurve : ∀ c t, K.curve (ring c) t =
      Canon.ChainMail.pairMeridian (capRow W) ((capRow W).idxOf (c, true)) (-(2 * π * t)) :=
    fun c t => by
      have hb := T.ring_tube c (tubeCover (t, 0)).1 0 (by simp)
      rw [show ((tubeCover (t, 0)).1, (0 : ℂ)) = tubeCover (t, 0) from rfl,
        onSolidTorus_tubeCover (T.isOpenTubeFamily.periodic _), T.isOpenTubeFamily.core] at hb
      rw [hb, ← ringPoint_zero (capRow W) _ t]
      rfl
  have meet : ∀ p q : Fin n × ℝ, F.toLink.shadow p.1 p.2 = F.toLink.shadow q.1 q.2 →
      p.1 = q.1 ∧ ∃ k : ℤ, q.2 = p.2 + k := fun p q e => by
    have hs : ∀ r : Fin n × ℝ, F.toLink.shadow r.1 r.2 = Canon.ChainMail.meridianShadow (capRow W)
        ((capRow W).idxOf (e₃ r.1, true)) (-(2 * π * r.2)) := fun r => by
      rw [Canon.ChainMail.meridianShadow_eq, ← hcurve]
      rfl
    rw [hs, hs, Canon.ChainMail.meridianShadow_eq_iff] at e
    obtain ⟨hpq, k, hk⟩ := e
    refine ⟨e₃.injective ((congrArg Prod.fst ((List.idxOf_inj (mem_capRow _)).1 hpq) :)), -k,
      mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) ?_⟩
    push_cast
    linarith
  have same : ∀ p q : Fin n × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      F.toLink.shadow p.1 p.2 = F.toLink.shadow q.1 q.2 → p = q := fun p q hp hq e => by
    obtain ⟨h1, k, hk⟩ := meet p q e
    obtain rfl : k = 0 := by
      have h2 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hp.2, hq.1], by linarith [hp.1, hq.2]⟩
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    exact Prod.ext h1 (by simpa using hk.symm)
  exact HandleCalculus.linkingMatrix_blackboard_eq_zero (L := F.toLink)
    ⟨fun i t => himm _ t, fun p q r hp hq _ e _ => .inl (same p q hp hq e),
      fun p q hp hq hne e => (hne (same p q hp hq e)).elim⟩
    fun p ⟨q, _, hne, e⟩ => hne (meet q p e)

variable {Y : ClosedOrientedManifold 3}
  {β : levelSet W.toAbstractSimplicialComplex level → Y.carrier}
  {torus : W.Simplex 2 → Circle × ℂ → Y.carrier}

/-- **The numbered picture of a level model.** For a numbering of the triangles some framed link
of the tetrahedra with linking matrix zero and one of the triangles apart from it number the word,
and present the level model joined to the sphere. -/
theorem exists_levelModel_numberedPicture (h : IsLevelModel W Y β torus)
    (e₂ : Fin m ≃ W.Simplex 2) :
    ∃ (N : ClosedOrientedManifold 3) (T' : Fin m → ℝ → TangentBundle (𝓡 3) N.carrier)
      (F K : SpatialFramedLink) (e : Fin m ≃ Fin K.numComponents)
      (eF : W.Simplex 3 ≃ Fin F.numComponents) (hap : K.IsApart F),
      IsPairPresentation N T' F K e ∧
      IsSphereJoin (W.Simplex 4) Y (fun i => torusBand W torus (e₂ i)) N T' ∧
      F.linkingMatrix = 0 ∧
      IsNumberedDiagram (F := K.join F hap)
        (word W (fun σ => Fin.castAdd F.numComponents (e₂.symm.trans e σ))
          (fun τ => Fin.natAdd K.numComponents (eF τ))) := by
  obtain ⟨A, hend, K₀, tube, ring, comp, T, himm, strand, hA, hK, hframe, hstrand, hrange, hN⟩ :=
    exists_levelModel_picture h
  obtain ⟨e₀, he₂, he₃, hd⟩ := exists_isNumberedDiagram_word (fun ξ => hA (isPositive W ξ))
    (fun ξ => hend (isPositive W ξ)) hK T (strand := strand) (fun τ i => hstrand ((τ, true), i))
    himm
  set e₃ := (Fintype.equivFin (W.Simplex 3)).symm
  obtain ⟨N, T', hP, hJ⟩ := hN e₂ e₃
  set f := e₂.toEmbedding.trans strand
  set f' := e₃.toEmbedding.trans ⟨ring, T.injective_ring⟩
  have hfr : ∀ i, (K₀.blackboard himm).framingNumber i =
      (tubeLink T.isOpenTubeFamily).framingNumber i := fun i =>
    (framingNumber_tubeLink hframe i).symm
  have hap : ((tubeLink T.isOpenTubeFamily).selectComponents f).IsApart
      ((K₀.blackboard himm).selectComponents f') :=
    isApart_selectComponents fun i j e =>
      (hrange ▸ mem_range_self (e₂ i) : strand (e₂ i) ∈ (range ring)ᶜ) ⟨e₃ j, e.symm⟩
  let σ : Fin K₀.numComponents ≃ Fin (m + Fintype.card (W.Simplex 3)) :=
    e₀.symm.trans ((e₂.symm.sumCongr e₃.symm).trans finSumFinEquiv)
  have hl : ∀ Δ, σ (strand Δ) = Fin.castAdd _ (e₂.symm Δ) := fun Δ => by
    rw [← congrFun he₂ Δ]
    simp [σ]
  have hr : ∀ τ, σ (ring τ) = Fin.natAdd m (e₃.symm τ) := fun τ => by
    rw [← congrFun he₃ τ]
    simp [σ]
  have hiso := isIsotopicVia_join_selectComponents (L := K₀) (f := f) (f' := f') hfr hap σ
    (fun i => by simpa [f] using hl (e₂ i)) fun j => by simpa [f'] using hr (e₃ j)
  have hnum := hd.colourStrands_of_isIsotopicVia hiso
  have e := colourStrands_word (Coupon := NoCoupon (Fin (m + Fintype.card (W.Simplex 3))))
    σ W strand ring
  rw [show (σ : _ → _) ∘ strand = _ from funext hl,
    show (σ : _ → _) ∘ ring = _ from funext hr] at e
  replace hnum := (congrArg (IsNumberedDiagram
    (F := ((tubeLink T.isOpenTubeFamily).selectComponents f).join
      ((K₀.blackboard himm).selectComponents f') hap)) e).mp hnum
  exact ⟨N, T', (K₀.blackboard himm).selectComponents f',
    (tubeLink T.isOpenTubeFamily).selectComponents f, Equiv.refl (Fin m), e₃.symm, hap, hP, hJ,
    linkingMatrix_rings_eq_zero T himm e₃, hnum⟩

end HandleCalculus.ChainMail

end
