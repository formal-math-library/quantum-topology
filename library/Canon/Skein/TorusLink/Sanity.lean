/-
Tests for the links `L_{p,q}` of the thickened torus.
-/
import Canon.Skein.TorusLink
import Canon.Skein.TorusGenerators
import Canon.Lemmas.Skein.TorusLinkClass
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Torus.CircleCurve

/-!
# Tests for `Skein.torusLink`

* Representatives: for coprime `p` and `q` the link `L_{p,q}` is the class of a framed link
  whose underlying set is the annulus over the curve `Skein.torusSlopeCurve p q`; the vertical
  annulus over the curve between any two heights is in the class; so is an annulus lying in the
  level torus of height `0`, a neighbourhood of the curve there.
* `L_{-p,-q} = L_{p,q}`.
* The class of `L_{p,q}` in the skein algebra of the torus is the class of the curve of slope
  `(p, q)`, the threaded element `(p, q)_T` of Frohman and Gelca; `L_{0,1}`, `L_{1,0}` and
  `L_{1,1}` give the generators `x`, `y` and `z`.
* For coprime pairs, `L_{p,q} = L_{r,s}` only if `(r, s)` is `(p, q)` or `(-p, -q)`.
* Every framed link in the class `L_{p,q}` is connected.
* Non-examples: `L_{p,q}` is not the empty link; `L_{0,1} ≠ L_{1,0}` and `L_{1,1} ≠ L_{1,-1}`.
* Pairs which are not coprime: a multiple `(g p, g q)`, `g ≠ 0`, gives the link of `(p, q)`, and
  the pair `(0, 0)` gives the empty link.
-/

namespace Skein.TorusLinkSanity

open scoped Manifold
open TorusProductToSum

/-! ### Representatives -/

/-- For coprime `p` and `q` the link `L_{p,q}` is the class of a framed link whose underlying
set is the product of the curve of slope `(p, q)` with the segment of heights `[-1, 1]`. -/
theorem exists_framedLink_torusLink {p q : ℤ} (h : IsCoprime p q) :
    ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L : Set ((Circle × Circle) × ℝ)) =
        Set.range (torusSlopeCurve p q h) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      torusLink p q = Quotient.mk (FramedLink.isotopySetoid _ _) L :=
  ⟨FramedLink.ofSet _ (torusCurve p q ×ˢ Set.Icc (-1 : ℝ) 1),
    coe_ofSet_torusCurve_prod_Icc h (by norm_num), rfl⟩

/-- The level does not matter: for coprime `p` and `q`, every framed link which is the vertical
annulus over the curve of slope `(p, q)` between two heights `a < b` is in the class
`L_{p,q}`. -/
theorem torusLink_eq_mk_of_coe_eq {p q : ℤ} (h : IsCoprime p q) {a b : ℝ} (hab : a < b)
    {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (hL : (L : Set ((Circle × Circle) × ℝ)) = torusCurve p q ×ˢ Set.Icc a b) :
    torusLink p q = Quotient.mk (FramedLink.isotopySetoid _ _) L := by
  have e : L = FramedLink.ofSet _ (torusCurve p q ×ˢ Set.Icc a b) :=
    FramedLink.ext (hL.trans (coe_ofSet_torusCurve_prod_Icc h hab).symm)
  rw [e]
  exact Quotient.sound (isotopicB_ofSet_torusCurve_prod_Icc h (by norm_num) hab)

/-- An annulus parallel to the boundary.  Let `p s - q r = 1`.  The points
`(w ^ p * exp (i θ) ^ r, w ^ q * exp (i θ) ^ s)`, `w` on the circle and `-1 ≤ θ ≤ 1`, form an
annulus in the level torus of height `0`, a neighbourhood there of the curve of slope `(p, q)`,
its core `θ = 0`.  It is a framed link of the thickened torus. -/
theorem exists_framedLink_level {p q r s : ℤ} (h : p * s - q * r = 1) :
    ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun x : Circle × Set.Icc (-1 : ℝ) 1 =>
          (x.1 ^ p * Circle.exp x.2 ^ r, x.1 ^ q * Circle.exp x.2 ^ s)) ×ˢ {(0 : ℝ)} :=
  exists_framedLink_level_annulus h

/-- Every framed link which is the annulus of the level torus of height `0` around the curve of
slope `(p, q)` is in the class `L_{p,q}`: the link `L_{p,q}` is the class of an annulus parallel
to the boundary. -/
theorem torusLink_eq_mk_of_coe_eq_level {p q r s : ℤ} (h : p * s - q * r = 1)
    {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (hL : (L : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun x : Circle × Set.Icc (-1 : ℝ) 1 =>
        (x.1 ^ p * Circle.exp x.2 ^ r, x.1 ^ q * Circle.exp x.2 ^ s)) ×ˢ {(0 : ℝ)}) :
    torusLink p q = Quotient.mk (FramedLink.isotopySetoid _ _) L := by
  have hc : IsCoprime p q := ⟨s, -r, by linear_combination h⟩
  exact Quotient.sound (isotopicB_torusCurve_prod_Icc_level h
    (coe_ofSet_torusCurve_prod_Icc hc (by norm_num)) hL)

/-! ### Unoriented links -/

/-- The pairs `(p, q)` and `(-p, -q)` give the same link. -/
theorem torusLink_neg_neg (p q : ℤ) : torusLink (-p) (-q) = torusLink p q := by
  unfold torusLink
  rw [torusCurve_neg_neg]

/-! ### The class in the skein algebra -/

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- For coprime `p` and `q`, the class in the skein algebra of the torus of every framed link in
the class `L_{p,q}` is the class of the curve of slope `(p, q)`. -/
theorem mk_eq_curveClass_of_mk_eq_torusLink {p q : ℤ} (h : IsCoprime p q)
    {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (hL : Quotient.mk (FramedLink.isotopySetoid _ _) L = torusLink p q) :
    SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L =
      curveClass Surface.torusOrientation R A (torusCurve p q) := by
  rw [← torusThreaded_of_isCoprime R A h]
  exact (SkeinModule.mk_eq_of_isotopic _ R A (Quotient.exact hL)).trans
    (mk_ofSet_torusCurve_prod_Icc R A h (by norm_num))

/-- For coprime `p` and `q`, the class in the skein algebra of the torus of every framed link in
the class `L_{p,q}` is the threaded element `(p, q)_T` of Frohman and Gelca. -/
theorem mk_eq_torusThreaded_of_mk_eq_torusLink {p q : ℤ} (h : IsCoprime p q)
    {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (hL : Quotient.mk (FramedLink.isotopySetoid _ _) L = torusLink p q) :
    SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L =
      torusThreaded R A (p, q) :=
  (SkeinModule.mk_eq_of_isotopic _ R A (Quotient.exact hL)).trans
    (mk_ofSet_torusCurve_prod_Icc R A h (by norm_num))

/-- The class of `L_{0,1}` in the skein algebra of the torus is the generator `x`. -/
theorem mk_eq_torusX_of_mk_eq_torusLink
    {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (hL : Quotient.mk (FramedLink.isotopySetoid _ _) L = torusLink 0 1) :
    SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L = torusX R A :=
  mk_eq_curveClass_of_mk_eq_torusLink R A isCoprime_one_right hL

/-- The class of `L_{1,0}` in the skein algebra of the torus is the generator `y`. -/
theorem mk_eq_torusY_of_mk_eq_torusLink
    {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (hL : Quotient.mk (FramedLink.isotopySetoid _ _) L = torusLink 1 0) :
    SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L = torusY R A :=
  mk_eq_curveClass_of_mk_eq_torusLink R A isCoprime_one_left hL

/-- The class of `L_{1,1}` in the skein algebra of the torus is the generator `z`. -/
theorem mk_eq_torusZ_of_mk_eq_torusLink
    {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (hL : Quotient.mk (FramedLink.isotopySetoid _ _) L = torusLink 1 1) :
    SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L = torusZ R A :=
  mk_eq_curveClass_of_mk_eq_torusLink R A isCoprime_one_left hL

/-! ### The labelling is faithful up to sign -/

/-- For coprime pairs, the links `L_{p,q}` and `L_{r,s}` are equal exactly when `(r, s)` is
`(p, q)` or `(-p, -q)`. -/
theorem torusLink_eq_iff {p q r s : ℤ} (h : IsCoprime p q) (h' : IsCoprime r s) :
    torusLink p q = torusLink r s ↔ (r, s) = (p, q) ∨ (r, s) = (-p, -q) := by
  constructor
  · intro he
    by_contra hcon
    rw [not_or] at hcon
    exact not_isotopicB_ofSet_torusCurve_prod_Icc h h' hcon.1 hcon.2 (by norm_num) (by norm_num)
      (Quotient.exact he)
  · rintro (e | e)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact (torusLink_neg_neg p q).symm

/-- The links of the two circle factors are different. -/
theorem torusLink_zero_one_ne : torusLink 0 1 ≠ torusLink 1 0 := by
  intro he
  rcases (torusLink_eq_iff isCoprime_one_right isCoprime_one_left).1 he with e | e
  · exact absurd (congrArg Prod.fst e) (by norm_num)
  · exact absurd (congrArg Prod.fst e) (by norm_num)

/-- The links of the two diagonals are different. -/
theorem torusLink_one_one_ne : torusLink 1 1 ≠ torusLink 1 (-1) := by
  intro he
  rcases (torusLink_eq_iff isCoprime_one_left isCoprime_one_left).1 he with e | e
  · exact absurd (congrArg Prod.snd e) (by norm_num)
  · exact absurd (congrArg Prod.fst e) (by norm_num)

/-! ### One component, not empty -/

/-- For coprime `p` and `q`, the underlying set of every framed link in the class `L_{p,q}` has
exactly one connected component: the link is a single annulus. -/
theorem card_connectedComponents_of_mk_eq_torusLink {p q : ℤ} (h : IsCoprime p q)
    {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (hL : Quotient.mk (FramedLink.isotopySetoid _ _) L = torusLink p q) :
    Nat.card (ConnectedComponents (L : Set ((Circle × Circle) × ℝ))) = 1 := by
  have h1 : L.numComponentsB = (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (torusCurve p q ×ˢ Set.Icc (-1 : ℝ) 1)).numComponentsB :=
    FramedLink.IsotopicB.numComponents_eq (Quotient.exact hL)
  show L.numComponentsB = 1
  rw [h1]
  show Nat.card (ConnectedComponents ((FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
    (torusCurve p q ×ˢ Set.Icc (-1 : ℝ) 1) :
      FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)) :
        Set ((Circle × Circle) × ℝ))) = 1
  rw [coe_ofSet_torusCurve_prod_Icc h (by norm_num)]
  have hconn : IsConnected (torusCurve p q ×ˢ Set.Icc (-1 : ℝ) 1) :=
    (isConnected_range (by fun_prop)).prod (isConnected_Icc (by norm_num))
  have : ConnectedSpace (torusCurve p q ×ˢ Set.Icc (-1 : ℝ) 1 : Set ((Circle × Circle) × ℝ)) :=
    isConnected_iff_connectedSpace.1 hconn
  exact Nat.card_unique

/-- For coprime `p` and `q` the link `L_{p,q}` is not the empty link. -/
theorem torusLink_ne_mk_empty {p q : ℤ} (h : IsCoprime p q) :
    torusLink p q ≠ Quotient.mk (FramedLink.isotopySetoid _ _) ∅ := by
  intro he
  have h0 := (FramedLink.mk_eq_mk_empty_iff _).1 he
  have h1 := (FramedLink.eq_empty_iff _).1 h0
  rw [coe_ofSet_torusCurve_prod_Icc h (by norm_num)] at h1
  have hmem : (((1 : Circle), (1 : Circle)), (0 : ℝ)) ∈
      torusCurve p q ×ˢ Set.Icc (-1 : ℝ) 1 :=
    ⟨⟨1, by simp⟩, by norm_num, by norm_num⟩
  rw [h1] at hmem
  exact hmem

/-! ### Pairs which are not coprime -/

/-- A non-zero multiple of a pair gives the link of the pair. -/
theorem torusLink_mul {g : ℤ} (hg : g ≠ 0) (p q : ℤ) :
    torusLink (g * p) (g * q) = torusLink p q := by
  unfold torusLink
  rw [show torusCurve (g * p) (g * q) = torusCurve p q from Torus.range_slopeMap_mul hg p q]

/-- The pair `(0, 0)`, whose curve is a single point, gives the empty link. -/
theorem torusLink_zero_zero :
    torusLink 0 0 = Quotient.mk (FramedLink.isotopySetoid _ _) ∅ := by
  unfold torusLink
  rw [show torusCurve 0 0 = {((1 : Circle), (1 : Circle))} from Torus.range_slopeMap_zero,
    FramedLink.ofSet_singleton_prod_Icc]

end Skein.TorusLinkSanity
