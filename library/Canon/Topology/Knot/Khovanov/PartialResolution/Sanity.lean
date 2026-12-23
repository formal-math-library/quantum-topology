import Canon.Topology.Knot.Khovanov.PartialResolution

noncomputable section

namespace PartialResolutionSanity

open Khovanov

section General

variable {R : Type} [CommRing R] {X : Type} [Fintype X] [DecidableEq X]
  {res : (X → Bool) → Set (ℝ × ℝ)}

omit [DecidableEq X] in
/-- The summands on `∗0` and on `∗1` meet in `0`: the projection onto `∗0` kills the part on `∗1`.
See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-khovanov-complex-of-a-partially-resolved-diagram. -/
theorem facePart_false_facePart_true (a : X) (o n : ℤ) (f : ChainGroup R res o n) :
    facePart res (fun J => J a = false) o n (facePart res (fun J => J a = true) o n f) = 0 := by
  refine DFinsupp.ext fun J => ?_
  rw [facePart_apply, facePart_apply]
  cases J.1 a <;> simp

omit [DecidableEq X] in
/-- The summands on `∗1` and on `∗0` meet in `0`: the projection onto `∗1` kills the part on `∗0`.
See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-khovanov-complex-of-a-partially-resolved-diagram. -/
theorem facePart_true_facePart_false (a : X) (o n : ℤ) (f : ChainGroup R res o n) :
    facePart res (fun J => J a = true) o n (facePart res (fun J => J a = false) o n f) = 0 := by
  refine DFinsupp.ext fun J => ?_
  rw [facePart_apply, facePart_apply]
  cases J.1 a <;> simp

/-- Lee's displayed identity, p. 7: `d′(y + z) = d′₀(y) + d′_{0→1}(y) + d′|_{∗1}(z)` for `y` on
`∗0` and `z` on `∗1` (Lee writes the last part `−d′₁(z)`).
See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-khovanov-complex-of-a-partially-resolved-diagram. -/
theorem differential_add (edge : ∀ J x, J x = false →
      CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true))
    (s : (X → Bool) → X → ℤˣ) (a : X) (o n : ℤ) (y z : ChainGroup R res o n)
    (hy : facePart res (fun J => J a = false) o n y = y)
    (hz : facePart res (fun J => J a = true) o n z = z) :
    differential R edge s o n (y + z) = faceDifferential edge s a false o n y +
      zeroToOne edge s a o n y - (-faceDifferential edge s a true o n z) := by
  have hy' : facePart res (fun J => J a = true) o n y = 0 := by
    rw [← hy]; exact facePart_true_facePart_false a o n y
  have hz' : facePart res (fun J => J a = false) o n z = 0 := by
    rw [← hz]; exact facePart_false_facePart_true a o n z
  rw [differential_eq_faceDifferential_add_zeroToOne edge s a o n]
  simp only [faceDifferential, zeroToOne, LinearMap.add_apply, LinearMap.comp_apply, map_add,
    hy', hz', map_zero, add_zero, zero_add, sub_neg_eq_add]

/-- `d′_{0→1}` vanishes on the summand `∗1`: it is not the whole of `d′`.
See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-part-d-0-to-1-of-the-khovanov-differential. -/
theorem zeroToOne_facePart_true (edge : ∀ J x, J x = false →
      CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true))
    (s : (X → Bool) → X → ℤˣ) (a : X) (o n : ℤ) (f : ChainGroup R res o n) :
    zeroToOne edge s a o n (facePart res (fun J => J a = true) o n f) = 0 := by
  rw [zeroToOne, LinearMap.comp_apply, LinearMap.comp_apply, facePart_false_facePart_true,
    map_zero, map_zero]

omit [DecidableEq X] in
/-- The projection onto the summand on the vertices with `P` is idempotent.

See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-khovanov-complex-of-a-partially-resolved-diagram. -/
theorem facePart_facePart (P : (X → Bool) → Prop) [DecidablePred P] (o n : ℤ)
    (f : ChainGroup R res o n) : facePart res P o n (facePart res P o n f) = facePart res P o n f :=
  by
  refine DFinsupp.ext fun J => ?_
  rw [facePart_apply, facePart_apply]
  split_ifs <;> rfl

/-- On a Khovanov cube complex (`d² = 0`) the summand `C(D′(∗1))` is a subcomplex: the part of
`d′` on it squares to zero.
See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-khovanov-complex-of-a-partially-resolved-diagram. -/
theorem faceDifferential_true_comp_self [∀ J, Fintype (ConnectedComponents (res J))]
    {edge : ∀ J x, J x = false →
      CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true)}
    (C : CubeComplex R res edge) (a : X) (o n : ℤ) :
    faceDifferential edge C.sign a true o (n + 1) ∘ₗ faceDifferential edge C.sign a true o n =
      0 := by
  refine LinearMap.ext fun f => ?_
  have h₀ := LinearMap.congr_fun
    (facePart_false_comp_differential_comp_facePart_true edge C.sign a o n) f
  have h₁ := LinearMap.congr_fun
    (facePart_false_add_facePart_true (R := R) (res := res) a o (n + 1))
    (differential R edge C.sign o n (facePart res (fun J => J a = true) o n f))
  have h₂ := LinearMap.congr_fun (C.d_comp_d o n) (facePart res (fun J => J a = true) o n f)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.add_apply,
    LinearMap.id_apply] at h₀ h₁ h₂
  rw [h₀, zero_add] at h₁
  simp only [faceDifferential, LinearMap.comp_apply, LinearMap.zero_apply, h₁, h₂, map_zero]

/-- On a Khovanov cube complex, `d′_{0→1}` intertwines the diagonal parts:
`d′_{0→1} ∘ d′₀ + d′|_{∗1} ∘ d′_{0→1} = 0`, i.e. with Lee's `d′|_{∗1} = −d′₁` it is a chain map
`C(D′(∗0)) → C(D′(∗1))[−1]`; so `Ker d′_{0→1}` is a subcomplex.
See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-part-d-0-to-1-of-the-khovanov-differential. -/
theorem zeroToOne_comp_add_comp_zeroToOne [∀ J, Fintype (ConnectedComponents (res J))]
    {edge : ∀ J x, J x = false →
      CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true)}
    (C : CubeComplex R res edge) (a : X) (o n : ℤ) :
    zeroToOne edge C.sign a o (n + 1) ∘ₗ faceDifferential edge C.sign a false o n +
      faceDifferential edge C.sign a true o (n + 1) ∘ₗ zeroToOne edge C.sign a o n = 0 := by
  refine LinearMap.ext fun f => ?_
  have h₁ := LinearMap.congr_fun
    (facePart_false_add_facePart_true (R := R) (res := res) a o (n + 1))
    (differential R edge C.sign o n (facePart res (fun J => J a = false) o n f))
  have h₂ := LinearMap.congr_fun (C.d_comp_d o n) (facePart res (fun J => J a = false) o n f)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.add_apply,
    LinearMap.id_apply] at h₁ h₂
  simp only [zeroToOne, faceDifferential, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.zero_apply, facePart_facePart]
  rw [← map_add, ← map_add, h₁, h₂, map_zero]

end General

/-- The empty planar set at every vertex of the square cube `Fin 2 → Bool`, so that every `M_J`
is the tensor power of `A` over no factor.

See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-khovanov-complex-of-a-partially-resolved-diagram. -/
abbrev emptyRes : (Fin 2 → Bool) → Set (ℝ × ℝ) := fun _ => ∅

/-- Identity edge maps on the square cube with the empty resolutions.

See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-khovanov-complex-of-a-partially-resolved-diagram. -/
def idEdge : ∀ (J : Fin 2 → Bool) (x : Fin 2), J x = false →
    CubeModule ℤ emptyRes J →ₗ[ℤ] CubeModule ℤ emptyRes (Function.update J x true) :=
  fun _ _ _ => LinearMap.id

/-- All edge signs `+1`.

See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-khovanov-complex-of-a-partially-resolved-diagram. -/
def oneSign : (Fin 2 → Bool) → Fin 2 → ℤˣ := fun _ _ => 1

/-- The vertex `00` of the square cube, in degree `0`.

See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-khovanov-complex-of-a-partially-resolved-diagram. -/
def v00 : Vertex (Fin 2) 0 0 := ⟨![false, false], by decide⟩

/-- The vertex `10` of the square cube (crossing `0` changed), in degree `1`.

See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-khovanov-complex-of-a-partially-resolved-diagram. -/
def v10 : Vertex (Fin 2) 0 (0 + 1) := ⟨Function.update ![false, false] 0 true, by decide⟩

/-- The vertex `01` of the square cube (crossing `1` changed), in degree `1`.

See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-khovanov-complex-of-a-partially-resolved-diagram. -/
def v01 : Vertex (Fin 2) 0 (0 + 1) := ⟨Function.update ![false, false] 1 true, by decide⟩

/-- On the square cube, `d′_{0→1}` for the crossing `0` sends a chain at `00` to the same chain
at `10` and drops the edge to `01`.
See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-part-d-0-to-1-of-the-khovanov-differential. -/
theorem zeroToOne_v00 (t : CubeModule ℤ emptyRes v00.1) :
    zeroToOne idEdge oneSign 0 0 0 (DirectSum.lof ℤ _ (fun J => CubeModule ℤ emptyRes J.1) v00 t) =
      DirectSum.lof ℤ _ (fun J => CubeModule ℤ emptyRes J.1) v10 t := by
  rw [zeroToOne, LinearMap.comp_apply, LinearMap.comp_apply, facePart_lof,
    if_pos (show v00.1 0 = false from rfl), differential, DirectSum.toModule_lof,
    LinearMap.sum_apply, Fin.sum_univ_two, dif_pos (show v00.1 0 = false from rfl),
    dif_pos (show v00.1 1 = false from rfl)]
  simp only [LinearMap.comp_apply, idEdge, LinearMap.id_apply, oneSign, Units.val_one, one_smul,
    map_add, facePart_lof]
  rw [if_pos (show Function.update v00.1 0 true 0 = true from rfl),
    if_neg (show ¬Function.update v00.1 1 true 0 = true by decide), add_zero]
  rfl

/-- On the square cube, `d′₀` for the crossing `0` sends a chain at `00` to the same chain at
`01` and drops the edge to `10`.
See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-khovanov-complex-of-a-partially-resolved-diagram. -/
theorem faceDifferential_v00 (t : CubeModule ℤ emptyRes v00.1) :
    faceDifferential idEdge oneSign 0 false 0 0
        (DirectSum.lof ℤ _ (fun J => CubeModule ℤ emptyRes J.1) v00 t) =
      DirectSum.lof ℤ _ (fun J => CubeModule ℤ emptyRes J.1) v01 t := by
  rw [faceDifferential, LinearMap.comp_apply, LinearMap.comp_apply, facePart_lof,
    if_pos (show v00.1 0 = false from rfl), differential, DirectSum.toModule_lof,
    LinearMap.sum_apply, Fin.sum_univ_two, dif_pos (show v00.1 0 = false from rfl),
    dif_pos (show v00.1 1 = false from rfl)]
  simp only [LinearMap.comp_apply, idEdge, LinearMap.id_apply, oneSign, Units.val_one, one_smul,
    map_add, facePart_lof]
  rw [if_neg (show ¬Function.update v00.1 0 true 0 = false by decide),
    if_pos (show Function.update v00.1 1 true 0 = false from rfl)]
  exact (zero_add _).trans rfl

end PartialResolutionSanity
