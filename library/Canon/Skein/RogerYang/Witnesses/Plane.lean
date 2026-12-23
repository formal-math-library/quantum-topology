/-
Generalized framed links and local configurations in the punctured plane.
-/
import Canon.Skein.RogerYang
import Canon.Lemmas.Skein.RogerYang.PlaneLinks

/-!
# Arcs and local configurations in the punctured plane

In the plane with the punctures `(0, 0)`, `(5, 0)`, `(-5, 0)` two straight arcs meet the puncture
in the middle at consecutive heights, and two bent arcs are their resolutions.  A small annulus
about a puncture is a puncture loop.

## Main results

* `Skein.RogerYang.Plane.exists_isPunctureTriple`: a puncture triple with its points.
* `Skein.RogerYang.Plane.exists_isPunctureLoopUnion`: a puncture loop.
* `Skein.RogerYang.Plane.exists_isCrossingTriple`, `exists_isTrivialLoopUnion`: a curl with its
  smoothings and a trivial loop in the plane without punctures.
-/

noncomputable section

namespace Skein.RogerYang.Plane

open scoped Manifold ContDiff
open Set

/-- The split of space into plane and height is a puncture ball at the origin. -/
theorem isPunctureBall_split {V : Set E2} (h0 : point 0 0 ∈ V)
    (hV : ∀ P ∈ V, |P 0| ≤ 3 → |P 1| ≤ 3 → P = point 0 0) :
    IsPunctureBall (Manifold.Orientation.euclidean 2) V (point 0 0) RibbonCurl.split := by
  refine ⟨isOrientedBall_splitEuclidean, fun x => point x.1 x.2, id, strictMono_id, rfl,
    fun p => rfl, fun p hp => ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩⟩
  · have e := hV _ h (by simpa [RibbonCurl.split] using hp 0)
      (by simpa [RibbonCurl.split] using hp 1)
    exact point_eq_iff.1 e
  · show point (p 0) (p 1) ∈ V
    rwa [h, h']

/-- Two straight arcs at the heights `1` and `-1` and their two resolutions form a puncture
triple; the left resolution passes over the positive second axis. -/
theorem exists_isPunctureTriple :
    ∃ Lp Ll Lr : Link threePunctures,
      IsPunctureTriple (Manifold.Orientation.euclidean 2) (point 0 0) Lp Ll Lr ∧
        (point 0 0, (1 : ℝ)) ∈ Lp.1 ∧ (point 0 0, (-1 : ℝ)) ∈ Lp.1 ∧
        (point 0 1, (0 : ℝ)) ∈ Ll.1 ∧ (point 0 (-1), (0 : ℝ)) ∈ Lr.1 ∧
        (point 0 1, (0 : ℝ)) ∉ Lr.1 :=
  exists_strands_resolutions_links

/-- The flat annulus around the only puncture is a puncture loop added to the empty link. -/
theorem exists_isPunctureLoopUnion :
    ∃ P : Link ({point 0 0} : Set E2),
      IsPunctureLoopUnion (Manifold.Orientation.euclidean 2) (point 0 0) (Link.empty _) P ∧
        P.1 = RibbonCurl.split '' standardAnnulus := by
  obtain ⟨P, hP⟩ := exists_link_framed (V := {point 0 0})
    (RibbonCurl.splitLink RibbonCurl.annulusLink) (by
      rintro p hp h
      rw [RibbonCurl.coe_splitLink, RibbonCurl.coe_annulusLink] at hp
      obtain ⟨q, ⟨-, h1, -⟩, rfl⟩ := hp
      obtain ⟨h0, h0'⟩ := point_eq_iff.1 (show point (q 0) (q 1) = point 0 0 from h)
      rw [h0, h0'] at h1
      norm_num at h1)
  rw [RibbonCurl.coe_splitLink, RibbonCurl.coe_annulusLink] at hP
  refine ⟨P, ⟨_, isPunctureBall_split rfl fun Q hQ _ _ => hQ, disjoint_empty _, ?_⟩, hP⟩
  rw [hP]
  exact (empty_union _).symm

/-- The upright curl and its smoothings form a crossing triple of the plane without punctures. -/
theorem exists_isCrossingTriple :
    ∃ Lp LA LB : Link (∅ : Set E2),
      IsCrossingTriple (Manifold.Orientation.euclidean 2) Lp LA LB ∧
        Lp.1 = RibbonCurl.curlLink ∧ LA.1 = RibbonCurl.zeroLink ∧
        LB.1 = RibbonCurl.inftyLink := by
  obtain ⟨P, A, B, h, e⟩ := exists_curl_crossing_links
  exact ⟨P, A, B, h, e⟩

/-- The flat annulus is a trivial loop added to the empty link of the plane without punctures. -/
theorem exists_isTrivialLoopUnion :
    ∃ O : Link (∅ : Set E2),
      IsTrivialLoopUnion (Manifold.Orientation.euclidean 2) (Link.empty _) O ∧
        O.1 = RibbonCurl.split '' standardAnnulus := by
  obtain ⟨O, hO⟩ := exists_link_framed (V := ∅)
    (RibbonCurl.splitLink RibbonCurl.annulusLink) fun _ _ => id
  rw [RibbonCurl.coe_splitLink, RibbonCurl.coe_annulusLink] at hO
  refine ⟨O, ⟨_, isOrientedBall_splitEuclidean, fun _ _ => id, disjoint_empty _, ?_⟩, hO⟩
  rw [hO]
  exact (empty_union _).symm

end Skein.RogerYang.Plane

end
