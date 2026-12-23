import Canon.Topology.Knot.Khovanov.LeeInvariance

noncomputable section

universe u

namespace Khovanov

variable {R : Type u} [CommRing R] {X : Type u} [Fintype X] [DecidableEq X]
  {res : (X → Bool) → Set (ℝ × ℝ)}

/-- The diagonal part `d′|_{∗b}` of `d′`, standing up to sign for the coboundary of `C(D′(∗b))`,
`D′(∗b)` the diagram `D′` with only the crossing `a`
resolved to its `b`-resolution: the part of the differential `d′` of the cube `res` (edge maps
`edge`, signs `s`) from the summand on the vertices `J` with `J a = b` to the same summand, that is
`P_b ∘ d′ ∘ P_b` with `P_b` the projection `Khovanov.facePart` onto that summand. For `b = 1` Lee
writes this part `−d′₁`.
See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-khovanov-complex-of-a-partially-resolved-diagram. -/
def faceDifferential (edge : ∀ J x, J x = false →
      CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true))
    (s : (X → Bool) → X → ℤˣ) (a : X) (b : Bool) (o n : ℤ) :
    ChainGroup R res o n →ₗ[R] ChainGroup R res o (n + 1) :=
  facePart res (fun J => J a = b) o (n + 1) ∘ₗ differential R edge s o n ∘ₗ
    facePart res (fun J => J a = b) o n

/-- The part `d′_{0→1}` of the differential `d′` of the cube `res` that maps from the summand
`C(D′(∗0))` (vertices `J` with `J a = 0`) to the summand `C(D′(∗1))[−1]{−1}` (vertices with
`J a = 1`): `P_1 ∘ d′ ∘ P_0`, with the edge signs of `d′`.
See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-part-d-0-to-1-of-the-khovanov-differential. -/
def zeroToOne (edge : ∀ J x, J x = false →
      CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true))
    (s : (X → Bool) → X → ℤˣ) (a : X) (o n : ℤ) :
    ChainGroup R res o n →ₗ[R] ChainGroup R res o (n + 1) :=
  facePart res (fun J => J a = true) o (n + 1) ∘ₗ differential R edge s o n ∘ₗ
    facePart res (fun J => J a = false) o n

omit [DecidableEq X] in
/-- The coordinate at the vertex `J` of the part of a chain on the vertices with `P`: the
coordinate of the chain if `P J`, else `0`.

See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-khovanov-complex-of-a-partially-resolved-diagram. -/
theorem facePart_apply (P : (X → Bool) → Prop) [DecidablePred P] (o n : ℤ)
    (f : ChainGroup R res o n) (J : Vertex X o n) :
    facePart res P o n f J = if P J.1 then f J else 0 := rfl

omit [DecidableEq X] in
/-- The part on the vertices with `P` of a chain at the single vertex `J`: the chain itself if
`P J`, else `0`.

See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-khovanov-complex-of-a-partially-resolved-diagram. -/
theorem facePart_lof (P : (X → Bool) → Prop) [DecidablePred P] (o n : ℤ) (J : Vertex X o n)
    (m : CubeModule R res J.1) :
    facePart res P o n (DirectSum.lof R _ (fun J : Vertex X o n => CubeModule R res J.1) J m) =
      if P J.1 then DirectSum.lof R _ (fun J : Vertex X o n => CubeModule R res J.1) J m
      else 0 :=
  DFinsupp.filter_single (β := fun J : Vertex X o n => CubeModule R res J.1)
    (fun J : Vertex X o n => P J.1) J m

omit [DecidableEq X] in
/-- As a group `C(D′)` is the direct sum of its summands on `∗0` and on `∗1`: the projections onto
the vertices with `J a = 0` and with `J a = 1` add up to the identity.
See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-khovanov-complex-of-a-partially-resolved-diagram. -/
theorem facePart_false_add_facePart_true (a : X) (o n : ℤ) :
    facePart (R := R) res (fun J => J a = false) o n + facePart res (fun J => J a = true) o n =
      LinearMap.id := by
  refine LinearMap.ext fun f => DFinsupp.ext fun J => ?_
  rw [LinearMap.add_apply, DirectSum.add_apply, facePart_apply, facePart_apply,
    LinearMap.id_apply]
  cases h : J.1 a <;> simp

/-- No part of `d′` maps from the summand `C(D′(∗1))` to the summand `C(D′(∗0))`: every edge of
the cube changes a `0`-resolution to a `1`-resolution, so it never leaves the vertices with
`J a = 1`.
See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-khovanov-complex-of-a-partially-resolved-diagram. -/
theorem facePart_false_comp_differential_comp_facePart_true
    (edge : ∀ J x, J x = false →
      CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true))
    (s : (X → Bool) → X → ℤˣ) (a : X) (o n : ℤ) :
    facePart res (fun J => J a = false) o (n + 1) ∘ₗ differential R edge s o n ∘ₗ
      facePart res (fun J => J a = true) o n = 0 := by
  refine DirectSum.linearMap_ext R fun J => LinearMap.ext fun m => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  by_cases hJ : J.1 a = true
  · rw [facePart_lof, if_pos hJ, differential, DirectSum.toModule_lof, LinearMap.sum_apply,
      map_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with hx
    · have hne : ¬Function.update J.1 x true a = false := by
        by_cases hax : a = x
        · subst hax; simp
        · simp [Function.update_of_ne hax, hJ]
      rw [LinearMap.smul_apply, LinearMap.comp_apply]
      refine (congrArg (facePart (R := R) res (fun J => J a = false) o (n + 1))
        (int_smul_eq_zsmul (M := ChainGroup R res o (n + 1)) _ _ _)).trans ?_
      rw [map_zsmul, facePart_lof, if_neg hne]
      exact zsmul_zero (α := ChainGroup R res o (n + 1)) _
    · simp
  · rw [facePart_lof, if_neg hJ, map_zero, map_zero]

/-- Lee's splitting of the coboundary: `d′(y + z) = d′₀(y) + d′_{0→1}(y) + d′|_{∗1}(z)` for
`y` on `∗0` and `z` on `∗1`, as an identity of maps: `d′ = d′₀ + d′_{0→1} + d′|_{∗1}`, with
`d′|_{∗1}` the part that Lee writes `−d′₁`.
See more: Lee, An endomorphism of the Khovanov invariant, §2.2.2 [Type I], unnumbered, pdf p. 7.
Catalogue: qt-con-khovanov-complex-of-a-partially-resolved-diagram. -/
theorem differential_eq_faceDifferential_add_zeroToOne
    (edge : ∀ J x, J x = false →
      CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true))
    (s : (X → Bool) → X → ℤˣ) (a : X) (o n : ℤ) :
    differential R edge s o n = faceDifferential edge s a false o n + zeroToOne edge s a o n +
      faceDifferential edge s a true o n := by
  refine LinearMap.ext fun f => ?_
  have h₀ := LinearMap.congr_fun (facePart_false_add_facePart_true (R := R) (res := res) a o n) f
  have h₁ := LinearMap.congr_fun
    (facePart_false_add_facePart_true (R := R) (res := res) a o (n + 1))
    (differential R edge s o n f)
  have h₂ := LinearMap.congr_fun
    (facePart_false_comp_differential_comp_facePart_true edge s a o n) f
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.zero_apply] at h₀ h₁ h₂
  simp only [faceDifferential, zeroToOne, LinearMap.add_apply, LinearMap.comp_apply]
  conv_lhs => rw [← h₁, ← h₀]
  rw [map_add, map_add, map_add, h₂]
  abel

end Khovanov
