import Canon.Lemmas.Checks.Manifold3.LinkBracket
import Canon.Manifold3.FiniteType.Sanity
import Canon.Published3.Manifold3.SublinkSurgery

/-!
# Tests of surgery along a sublink

The alternating sum of a framed link, existence and uniqueness of its terms, the term of the sublink
without components, sublinks of sublinks, the trefoil, and the great circle of the 3-sphere.
-/

namespace Published3.SublinkSurgerySanity

open scoped Manifold
open Manifold3 FiniteTypeSanity

variable {M : BordismB.ClosedOrientedManifold 3} {d : ℕ} {L : Knot.Link (𝓡 3) M.carrier d}
  {T : Knot.Tube L} {s : Finset (Fin d)} {c c' : HomologySphereClass}

/-- A sublink has at most one term. -/
theorem unique (h : IsSublinkSurgeryClass T s c) (h' : IsSublinkSurgeryClass T s c') : c = c' := by
  obtain ⟨W, hW, hS, rfl⟩ := h
  obtain ⟨W', hW', hS', rfl⟩ := h'
  exact (mk_eq_mk_iff W W' hW hW').2 (hS.diffeomorphic hS')

/-- The alternating sum of a framed link is the sum of its terms, with the sign `-1` for the
sublinks with an odd number of components. -/
theorem isLinkBracket_iff (R : Type*) [CommRing R] (x : HomologySphereClass →₀ R) :
    IsLinkBracket R T x ↔ ∃ c : Finset (Fin d) → HomologySphereClass,
      (∀ s, IsSublinkSurgeryClass T s (c s)) ∧
        x = ∑ s, (-1 : R) ^ s.card • Finsupp.single (c s) 1 := by
  constructor
  · rintro ⟨W, hW, hS, rfl⟩
    exact ⟨fun s => HomologySphereClass.mk (W s) (hW s), fun s => ⟨W s, hW s, hS s, rfl⟩, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    choose W hW hS h using hc
    exact ⟨W, hW, hS, by simp only [h]⟩

/-- In the domain of the source, an algebraically split link with framings `1` and `-1` in an
integral homology sphere, every sublink has exactly one term. -/
theorem existsUnique (hL : IsAlgebraicallySplit L) (hT : T.HasUnitFraming)
    (ho : T.PreservesOrientation M.orientation) (s : Finset (Fin d)) :
    ∃! c, IsSublinkSurgeryClass T s c := by
  obtain ⟨x, hx⟩ := (Checks.LinkBracket.exists_isLinkBracket_iff ℤ hL hT).2 ho
  obtain ⟨c, hc, -⟩ := (isLinkBracket_iff ℤ x).1 hx
  exact ⟨c s, hc s, fun c' hc' => unique hc' (hc s)⟩

/-- The term of the sublink without components is the class of the manifold itself. -/
theorem empty_iff (hM : IsIntegralHomologySphere (𝓡 3) M.carrier) :
    IsSublinkSurgeryClass T ∅ c ↔ c = HomologySphereClass.mk M hM := by
  have : IsEmpty ↥(∅ : Finset (Fin d)) := ⟨fun i => Finset.notMem_empty _ i.2⟩
  have h : IsSublinkSurgeryClass T ∅ (HomologySphereClass.mk M hM) :=
    ⟨M, hM, Clasper.isTubeSurgery_of_isEmpty_self _ _, rfl⟩
  exact ⟨fun h' => unique h' h, fun h' => h' ▸ h⟩

/-- The terms of a sublink of `L` are terms of `L`. -/
theorem sublink_iff {m : ℕ} (f : Fin m ↪ Fin d) (s : Finset (Fin m)) :
    IsSublinkSurgeryClass (T.sublink f) s c ↔ IsSublinkSurgeryClass T (s.map f) c :=
  exists₂_congr fun _ _ => and_congr_left' (Clasper.isTubeSurgery_reindex_iff
    (κ := fun i : (s.map f : Finset (Fin d)) => T i) (s.equivMap f))

/-- The term of a framed knot: surgery along its solid torus. -/
theorem knot_iff {K : Knot.Link (𝓡 3) M.carrier 1} (T : Knot.Tube K) :
    IsSublinkSurgeryClass T {0} c ↔ ∃ (W : BordismB.ClosedOrientedManifold 3)
      (hW : IsIntegralHomologySphere (𝓡 3) W.carrier),
      IsOrientedDehnSurgery M.orientation T (fun _ => 0) (fun _ => 1) W.orientation ∧
        c = HomologySphereClass.mk W hW :=
  exists₂_congr fun _ _ => and_congr_left' (isTubeSurgery_singleton_iff T _ _)

/-- The great circle of the 3-sphere with framing `1` or `-1`: surgery gives the 3-sphere back. -/
theorem greatCircle_iff (k : ℤ) (hk : k = 1 ∨ k = -1) :
    IsSublinkSurgeryClass (M := sphere) (Knot.SphereTube.tube k) {0} c ↔
      c = HomologySphereClass.mk sphere FiniteTypeSanity.isIntegralHomologySphere_sphere := by
  have h : IsSublinkSurgeryClass (M := sphere) (Knot.SphereTube.tube k) {0}
      (HomologySphereClass.mk sphere FiniteTypeSanity.isIntegralHomologySphere_sphere) :=
    (knot_iff _).2 ⟨sphere, FiniteTypeSanity.isIntegralHomologySphere_sphere,
      isOrientedDehnSurgery_tube_sphere k hk, rfl⟩
  exact ⟨fun h' => unique h' h, fun h' => h' ▸ h⟩

/-- The great circle of the 3-sphere with framing `0` has no term. -/
theorem not_greatCircle_zero :
    ¬ IsSublinkSurgeryClass (M := sphere) (Knot.SphereTube.tube 0) {0} c := fun h => by
  obtain ⟨W, hW, hS, -⟩ := (knot_iff _).1 h
  exact OrientedSurgerySanity.not_isIntegralHomologySphere_of_zero_surgery hS hW

/-- The trefoil of the 3-sphere with framing `1`: surgery gives another homology sphere. -/
theorem exists_trefoil : ∃ T : Knot.Tube (Knot.torusKnot 2 3 (by decide)), T.HasFraming 0 1 ∧
    ∃ c, IsSublinkSurgeryClass (M := sphere) T {0} c ∧
      c ≠ HomologySphereClass.mk sphere FiniteTypeSanity.isIntegralHomologySphere_sphere := by
  obtain ⟨T, W, hW, hf, -, hne, hS, -⟩ := exists_isLinkBracket_trefoil ℤ
  exact ⟨T, hf, _, (knot_iff _).2 ⟨W, hW, hS, rfl⟩, hne⟩

end Published3.SublinkSurgerySanity
