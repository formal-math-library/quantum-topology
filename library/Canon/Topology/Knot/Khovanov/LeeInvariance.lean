import Canon.Topology.Knot.Khovanov.Lee

open scoped TensorProduct DirectSum

noncomputable section

universe u

namespace Khovanov

variable {R : Type u} [CommRing R] {X : Type u} [Fintype X] [DecidableEq X]

/-- The part of a chain on the vertices `J` with `P J` (e.g. the face `CKh′(L(∗100))`): Mathlib's
`DFinsupp.filterLinearMap` on the vertex predicate.
See more: Rasmussen, Khovanov homology and the slice genus, §6, unnumbered, Reidemeister III Move,
Figures 7-8, construction completed p. 18.
Catalogue: qt-con-the-chain-map-3-realizing-invariance-of-the-lee-complex-unde. -/
def facePart (res : (X → Bool) → Set (ℝ × ℝ)) (P : (X → Bool) → Prop) [DecidablePred P]
    (o n : ℤ) : ChainGroup R res o n →ₗ[R] ChainGroup R res o n :=
  DFinsupp.filterLinearMap R (fun J : Vertex X o n => CubeModule R res J.1) fun J => P J.1

namespace Lee

variable {res res' : (X → Bool) → Set (ℝ × ℝ)} [∀ J, Fintype (ConnectedComponents (res J))]
  [∀ J, Fintype (ConnectedComponents (res' J))]
  {edge : ∀ J x, J x = false →
    CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true)}
  {edge₂ : ∀ J x, J x = false →
    CubeModule R res' J →ₗ[R] CubeModule R res' (Function.update J x true)}
  {C : CubeComplex R res edge} {C' : CubeComplex R res' edge₂}

variable (C) in
open Classical in
/-- The birth `ι : C(∗110) → C(∗010)` of the circle off the image of `f J` (on `P`, `J p = 1`):
`1` on it, the identity along `f J` elsewhere, times `-(-1)^{s}` (in `R`) for the edge
`∗010 → ∗110`.
See more: Rasmussen, Khovanov homology and the slice genus, §6, unnumbered, Reidemeister III Move,
Figures 7-8, construction completed p. 18.
Catalogue: qt-con-the-chain-map-3-realizing-invariance-of-the-lee-complex-unde. -/
def birthMap (p : X) (P : (X → Bool) → Prop) [DecidablePred P] (f : ∀ J, P J →
    ConnectedComponents (res J) → ConnectedComponents (res (Function.update J p false)))
    (o n : ℤ) : ChainGroup R res o (n + 1) →ₗ[R] ChainGroup R res o n :=
  DirectSum.toModule R _ _ fun J => if h : P J.1 ∧ J.1 p = true then
    (-((C.sign (Function.update J.1 p false) p : ℤ) : R)) • (DirectSum.lof R (Vertex X o n)
      (fun J' => CubeModule R res J'.1) ⟨Function.update J.1 p false, by
        have hJ := J.2
        have e : (Finset.univ.filter fun y => Function.update J.1 p false y = true) =
            (Finset.univ.filter fun y => J.1 y = true).erase p := by
          ext y; by_cases hy : y = p
          · subst hy
            simp only [Finset.mem_filter, Finset.mem_univ, Function.update_self,
              Bool.false_eq_true, and_false, Finset.mem_erase, ne_eq, not_true_eq_false,
              true_and, false_and]
          · simp only [Function.update_apply, Bool.if_false_left, Bool.and_eq_true,
              Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Finset.mem_filter,
              Finset.mem_univ, hy, not_false_eq_true, true_and, Finset.mem_erase, ne_eq]
        have hm : p ∈ Finset.univ.filter fun y => J.1 y = true := by
          simp only [Finset.mem_filter, Finset.mem_univ, h.2, and_self]
        have := Finset.card_pos.2 ⟨p, hm⟩
        rw [e, Finset.card_erase_of_mem hm]
        omega⟩ ∘ₗ Khovanov.mulAlong R (f J.1 h.1)) else 0

namespace LeeCube

variable (L : LeeCube C)

/-- `β′ = ι ∘ d′_{100→110} : CKh′(L(∗100)) → CKh′(L(∗010))`, coordinates `(p, q, c)`, `ι` the
birth of the circle at `∗010` along `f`.
See more: Rasmussen, Khovanov homology and the slice genus, §6, unnumbered, Reidemeister III Move,
Figures 7-8, construction completed p. 18.
Catalogue: qt-con-the-chain-map-3-realizing-invariance-of-the-lee-complex-unde. -/
def beta (p q c : X) (f : ∀ J, (J p = true ∧ J q = true ∧ J c = false) →
    ConnectedComponents (res J) → ConnectedComponents (res (Function.update J p false)))
    (o n : ℤ) : ChainGroup R res o n →ₗ[R] ChainGroup R res o n :=
  birthMap C p _ f o n ∘ₗ
    facePart res (fun J => J p = true ∧ J q = true ∧ J c = false) o (n + 1) ∘ₗ
    differential R L.edge' C.sign o n ∘ₗ
    facePart res (fun J => J p = true ∧ J q = false ∧ J c = false) o n

/-- The summand `X₁ = {x + β′(x) + y | x ∈ CKh′(L(∗100)), y ∈ CKh′(L(∗1))}` of `CKh′(L)`.
See more: Rasmussen, Khovanov homology and the slice genus, §6, unnumbered, Reidemeister III Move,
Figures 7-8, construction completed p. 18.
Catalogue: qt-con-the-chain-map-3-realizing-invariance-of-the-lee-complex-unde. -/
def summandOne (p q c : X) (f : ∀ J, (J p = true ∧ J q = true ∧ J c = false) →
    ConnectedComponents (res J) → ConnectedComponents (res (Function.update J p false)))
    (o n : ℤ) : Submodule R (ChainGroup R res o n) :=
  LinearMap.range ((LinearMap.id + L.beta p q c f o n) ∘ₗ
      facePart res (fun J => J p = true ∧ J q = false ∧ J c = false) o n) ⊔
    LinearMap.range (facePart res (fun J => J c = true) o n)

end LeeCube

/-- A Reidemeister III move between the Lee cubes `L`, `L̃` (Figure 7): crossings `a, b, c`, a
move disc off which `L(J) = L̃(J)`, the components of `L(∗100) ≅ L̃(∗010)` and of
`L(∗ab1) ≅ L̃(∗ab1)`, and the maps of components along which `ι` (`L`, `L̃`) is a birth; every
map of components is the identity on points off the disc. The disc is tight (`comp_off`): every
component of `L(J)` on the faces `∗1` and `∗100` reaches off it, so no circle of those faces lies
wholly inside the disc and `compOne`, `compFace` are determined on every component. Every edge
of both cubes is geometric: there are smoothing discs `K x`, with `K a, K b, K c` inside the
move disc, such that `L(J)`, `L(J[x := 1])` (and `L̃(J)`, `L̃(J[x := 1])`) agree off
`int (K x)` and the edge at `x` is the saddle (`m` or `Δ`) along the components meeting off
`int (K x)`. The cubes match along these identifications: the edge maps inside the `∗100` and
`∗1` faces are intertwined by them, the signs agree on every edge leaving those faces, each
birth is injective and misses exactly one component (the small circle, inside the disc), and
the merge `∗010 → ∗110` of `L` (`∗100 → ∗110` of `L̃`) is `m′` along a left inverse of the
birth. The relative sign of the two cubes is fixed (`sign_hex`): in `C` and in `C̃`, the four
edges leaving `∗100` and `∗010` have sign product `-1`.
See more: Rasmussen, Khovanov homology and the slice genus, §6, unnumbered, Reidemeister III Move,
Figures 7-8, construction completed p. 18.
Catalogue: qt-con-the-chain-map-3-realizing-invariance-of-the-lee-complex-unde. -/
structure ReidemeisterThree (L : LeeCube C) (L' : LeeCube C') where
  /-- The crossings `a`, `b`, `c` (coordinates `∗abc`). -/
  a : X
  /-- The second coordinate. -/
  b : X
  /-- The third coordinate; `L(∗1)` is the face `c = 1`. -/
  c : X
  a_ne_b : a ≠ b
  a_ne_c : a ≠ c
  b_ne_c : b ≠ c
  /-- The disc of the move. -/
  disc : Set (ℝ × ℝ)
  isClosedDisc : CurveDiagram.IsClosedDisc (ℝ × ℝ) disc
  eq_off : ∀ J, res J \ interior disc = res' J \ interior disc
  /-- The smoothing disc at each crossing (common to `L` and `L̃`). -/
  smoothingDisc : X → Set (ℝ × ℝ)
  smoothingDisc_a_subset : smoothingDisc a ⊆ disc
  smoothingDisc_b_subset : smoothingDisc b ⊆ disc
  smoothingDisc_c_subset : smoothingDisc c ⊆ disc
  /-- `L(J)` and `L(J[x := 1])` agree off the smoothing disc at `x`. -/
  res_eq_off : ∀ J x, res (Function.update J x true) \ interior (smoothingDisc x) =
    res J \ interior (smoothingDisc x)
  /-- `L̃(J)` and `L̃(J[x := 1])` agree off the smoothing disc at `x`. -/
  res'_eq_off : ∀ J x, res' (Function.update J x true) \ interior (smoothingDisc x) =
    res' J \ interior (smoothingDisc x)
  /-- Every edge of `C` is the saddle at `x` along the components meeting off `int (K x)`. -/
  isSaddleMapAlong : ∀ J x h, open scoped Classical in
    IsSaddleMapAlong R (ComponentsMeetOff (smoothingDisc x)) (edge J x h)
  /-- Every edge of `C̃` is the saddle at `x` along the components meeting off `int (K x)`. -/
  isSaddleMapAlong' : ∀ J x h, open scoped Classical in
    IsSaddleMapAlong R (ComponentsMeetOff (smoothingDisc x)) (edge₂ J x h)
  /-- The components of `L(∗100)` and `L̃(∗010)`. -/
  compOne : ∀ J, (J a = true ∧ J b = false ∧ J c = false) →
    ConnectedComponents (res J) ≃ ConnectedComponents (res' (J ∘ Equiv.swap a b))
  compOne_off : ∀ J h p (hp : p ∈ res J) (hp' : p ∈ res' (J ∘ Equiv.swap a b)),
    p ∉ interior disc → compOne J h (.mk ⟨p, hp⟩) = .mk ⟨p, hp'⟩
  /-- The components of `L(∗ab1)` and `L̃(∗ab1)`. -/
  compFace : ∀ J, J c = true → ConnectedComponents (res J) ≃ ConnectedComponents (res' J)
  compFace_off : ∀ J h p (hp : p ∈ res J) (hp' : p ∈ res' J),
    p ∉ interior disc → compFace J h (.mk ⟨p, hp⟩) = .mk ⟨p, hp'⟩
  /-- Tightness: every component of `L(J)` on the faces `∗1` and `∗100` has a point off
  `int disc`, so `compOne` and `compFace` are determined on every component. -/
  comp_off : ∀ J, (J c = true ∨ (J a = true ∧ J b = false ∧ J c = false)) →
    ∀ k : ConnectedComponents (res J), ∃ p, ∃ hp : p ∈ res J, p ∉ interior disc ∧
      ConnectedComponents.mk ⟨p, hp⟩ = k
  /-- `ι` of `L`: `L(∗110)` into `L(∗010)`, missing the small circle. -/
  birth : ∀ J, (J a = true ∧ J b = true ∧ J c = false) →
    ConnectedComponents (res J) → ConnectedComponents (res (Function.update J a false))
  birth_off : ∀ J h p (hp : p ∈ res J) (hp' : p ∈ res (Function.update J a false)),
    p ∉ interior disc → birth J h (.mk ⟨p, hp⟩) = .mk ⟨p, hp'⟩
  /-- `ι` of `L̃`: `L̃(∗110)` into `L̃(∗100)`, missing the small circle. -/
  birth' : ∀ J, (J b = true ∧ J a = true ∧ J c = false) →
    ConnectedComponents (res' J) → ConnectedComponents (res' (Function.update J b false))
  birth'_off : ∀ J h p (hp : p ∈ res' J) (hp' : p ∈ res' (Function.update J b false)),
    p ∉ interior disc → birth' J h (.mk ⟨p, hp⟩) = .mk ⟨p, hp'⟩
  /-- The signs of `C` and `C̃` agree on the edges leaving `L(∗100)`, `L̃(∗010)`, read along
  `J ↦ J ∘ swap a b`, `x ↦ swap a b x`. -/
  sign_one : ∀ J, (J a = true ∧ J b = false ∧ J c = false) → ∀ x, J x = false →
    C.sign J x = C'.sign (J ∘ Equiv.swap a b) (Equiv.swap a b x)
  /-- The signs of `C` and `C̃` agree on the edges leaving the faces `∗1`. -/
  sign_face : ∀ J, J c = true → ∀ x, J x = false → C.sign J x = C'.sign J x
  /-- The relative sign of the two cubes (Figure 7's compatible conventions): for `J` at `∗000`,
  the four edges leaving `∗100` and `∗010` have sign product `-1` in `C` (the `∗011` component
  of `ρ′₃ ∘ d′ = d̃′ ∘ ρ′₃` needs it) and in `C̃` (the `∗101` component). `sign_one`,
  `sign_face` and `d² = 0` do not fix it; where `d² = 0` forces every square to anticommute,
  the two halves are equivalent by `sign_face`. -/
  sign_hex : ∀ J, (J a = false ∧ J b = false ∧ J c = false) →
    C.sign (Function.update J b true) c * C.sign (Function.update J b true) a *
        C.sign (Function.update J a true) b * C.sign (Function.update J a true) c = -1 ∧
      C'.sign (Function.update J a true) c * C'.sign (Function.update J a true) b *
        C'.sign (Function.update J b true) a * C'.sign (Function.update J b true) c = -1
  /-- Along `compOne`, the edge maps of `L` and `L̃` inside `L(∗100) ≅ L̃(∗010)` commute. -/
  edge_one : ∀ J x (hx : J x = false) (hx' : (J ∘ Equiv.swap a b) x = false)
    (h : J a = true ∧ J b = false ∧ J c = false)
    (h' : Function.update J x true a = true ∧ Function.update J x true b = false ∧
      Function.update J x true c = false)
    (e : Function.update J x true ∘ Equiv.swap a b = Function.update (J ∘ Equiv.swap a b) x true),
    (PiTensorProduct.reindex R (fun _ => DualNumber R) ((compOne _ h').trans
        (Equiv.cast (congrArg (fun K => ConnectedComponents (res' K)) e)))).toLinearMap ∘ₗ
      L.edge' J x hx =
    L'.edge' (J ∘ Equiv.swap a b) x hx' ∘ₗ
      (PiTensorProduct.reindex R (fun _ => DualNumber R) (compOne J h)).toLinearMap
  /-- Along `compFace`, the edge maps of `L` and `L̃` inside the faces `∗1` commute. -/
  edge_face : ∀ J x (hx : J x = false) (h : J c = true) (h' : Function.update J x true c = true),
    (PiTensorProduct.reindex R (fun _ => DualNumber R) (compFace _ h')).toLinearMap ∘ₗ
      L.edge' J x hx =
    L'.edge' J x hx ∘ₗ
      (PiTensorProduct.reindex R (fun _ => DualNumber R) (compFace J h)).toLinearMap
  /-- The merge `L(∗010) → L(∗110)` is `m′` along a left inverse of `birth`. -/
  merge_birth : ∀ J (h : J a = true ∧ J b = true ∧ J c = false)
    (h0 : Function.update J a false a = false)
    (e : J = Function.update (Function.update J a false) a true),
    open scoped Classical in ∃ g, L.edge' (Function.update J a false) a h0 = Lee.mulAlong g ∧
      ∀ k, g (birth J h k) = cast (congrArg (fun K => ConnectedComponents (res K)) e) k
  /-- The merge `L̃(∗100) → L̃(∗110)` is `m′` along a left inverse of `birth'`. -/
  merge_birth' : ∀ J (h : J b = true ∧ J a = true ∧ J c = false)
    (h0 : Function.update J b false b = false)
    (e : J = Function.update (Function.update J b false) b true),
    open scoped Classical in ∃ g, L'.edge' (Function.update J b false) b h0 = Lee.mulAlong g ∧
      ∀ k, g (birth' J h k) = cast (congrArg (fun K => ConnectedComponents (res' K)) e) k
  birth_injective : ∀ J h, Function.Injective (birth J h)
  birth'_injective : ∀ J h, Function.Injective (birth' J h)
  /-- `birth` misses exactly one component of `L(∗010)`. -/
  birth_compl : ∀ J h, ∃! k, k ∉ Set.range (birth J h)
  /-- The component missed by `birth` (the small circle) lies inside the disc. -/
  birth_compl_inside : ∀ J h p (hp : p ∈ res (Function.update J a false)),
    ConnectedComponents.mk ⟨p, hp⟩ ∉ Set.range (birth J h) → p ∈ interior disc
  /-- `birth'` misses exactly one component of `L̃(∗100)`. -/
  birth'_compl : ∀ J h, ∃! k, k ∉ Set.range (birth' J h)
  /-- The component missed by `birth'` (the small circle) lies inside the disc. -/
  birth'_compl_inside : ∀ J h p (hp : p ∈ res' (Function.update J b false)),
    ConnectedComponents.mk ⟨p, hp⟩ ∉ Set.range (birth' J h) → p ∈ interior disc

namespace ReidemeisterThree

variable {L : LeeCube C} {L' : LeeCube C'} (T : ReidemeisterThree L L')

/-- `CKh′(L(∗100)) ⊕ CKh′(L(∗1)) → CKh′(L̃(∗010)) ⊕ CKh′(L̃(∗1))` along `compOne`, `compFace`,
zero on the other vertices.
See more: Rasmussen, Khovanov homology and the slice genus, §6, unnumbered, Reidemeister III Move,
Figures 7-8, construction completed p. 18.
Catalogue: qt-con-the-chain-map-3-realizing-invariance-of-the-lee-complex-unde. -/
def transport (o n : ℤ) : ChainGroup R res o n →ₗ[R] ChainGroup R res' o n :=
  DirectSum.toModule R _ _ fun J =>
    if h : J.1 T.a = true ∧ J.1 T.b = false ∧ J.1 T.c = false then
      DirectSum.lof R (Vertex X o n) (fun J' => CubeModule R res' J'.1)
        ⟨J.1 ∘ Equiv.swap T.a T.b, by
          rw [Finset.card_equiv (Equiv.swap T.a T.b)
            (t := Finset.univ.filter fun x => J.1 x = true) (by
              intro i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply])]
          exact J.2⟩ ∘ₗ
        (PiTensorProduct.reindex R (fun _ => DualNumber R) (T.compOne J.1 h)).toLinearMap
    else if h : J.1 T.c = true then
      DirectSum.lof R (Vertex X o n) (fun J' => CubeModule R res' J'.1) J ∘ₗ
        (PiTensorProduct.reindex R (fun _ => DualNumber R) (T.compFace J.1 h)).toLinearMap
    else 0

/-- Rasmussen's `ρ′₃ : X₁ → X̃₁`, `x + β′(x) + y ↦ x + β̃′(x) + y`.
See more: Rasmussen, Khovanov homology and the slice genus, §6, unnumbered, Reidemeister III Move,
Figures 7-8, construction completed p. 18.
Catalogue: qt-con-the-chain-map-3-realizing-invariance-of-the-lee-complex-unde. -/
def rho3 (o n : ℤ) : L.summandOne T.a T.b T.c T.birth o n →ₗ[R] ChainGroup R res' o n :=
  ((LinearMap.id + L'.beta T.b T.a T.c T.birth' o n) ∘ₗ T.transport o n).domRestrict _

end ReidemeisterThree

end Lee

end Khovanov
