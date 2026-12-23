import Canon.Topology.ThreeManifold.Lagrangian.Surface

universe u

/-- Wall's index is the signature of the form on the quotient. Let `V` be a finite-dimensional
real space and `A`, `B`, `C` subspaces, each isotropic for `ω`. Then there is a bilinear form `ψ`
on `U = A ∩ (B + C) / ((A ∩ B) + (A ∩ C))` with `ψ([a], [a′]) = ω(a, b′)` whenever `b′ ∈ B` and
`a′ + b′ ∈ C` (that is, `a′ + b′ + c′ = 0` with `c′ ∈ C`), and for every such `ψ` the index
`ω.wallIndex A B C` equals `sigPos ψ - sigNeg ψ`. The form of the pairs is the pullback of `ψ`
along the surjection `(a, b) ↦ [a]`, and neither count changes under such a pullback. The
antisymmetry of `ω` is not used.
See more: Walker, On Witten's 3-manifold invariants (1991), §18, unnumbered (p. 127).
Catalogue: qt-def-wall-s-triple-index. -/
theorem LinearMap.BilinForm.wallIndex_eq_signature_tripleForm {V : Type u} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {ω : LinearMap.BilinForm ℝ V}
    {A B C : Submodule ℝ V} (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) :
    (∃ ψ : LinearMap.BilinForm ℝ
        (↥(A ⊓ (B ⊔ C)) ⧸ (A ⊓ B ⊔ A ⊓ C).comap (A ⊓ (B ⊔ C)).subtype),
      ∀ (a a' : ↥(A ⊓ (B ⊔ C))) (b' : V), b' ∈ B → (a' : V) + b' ∈ C →
        ψ (Submodule.Quotient.mk a) (Submodule.Quotient.mk a') = ω a b') ∧
    ∀ ψ : LinearMap.BilinForm ℝ
        (↥(A ⊓ (B ⊔ C)) ⧸ (A ⊓ B ⊔ A ⊓ C).comap (A ⊓ (B ⊔ C)).subtype),
      (∀ (a a' : ↥(A ⊓ (B ⊔ C))) (b' : V), b' ∈ B → (a' : V) + b' ∈ C →
        ψ (Submodule.Quotient.mk a) (Submodule.Quotient.mk a') = ω a b') →
      ω.wallIndex A B C = (sigPos (LinearMap.BilinMap.toQuadraticMap ψ) : ℤ) -
        sigNeg (LinearMap.BilinMap.toQuadraticMap ψ) := by
  classical
  have key : ∀ {M N : Type u} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
      [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N] (Q : QuadraticForm ℝ M)
      (Q' : QuadraticForm ℝ N) (f : M →ₗ[ℝ] N), (∀ x, Q' (f x) = Q x) →
      sigPos Q ≤ sigPos Q' := by
    intro M N _ _ _ _ _ _ Q Q' f hf
    obtain ⟨W, hW, hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
    have hinj : Function.Injective (f.domRestrict W) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      by_contra hne
      have h' : 0 < Q (x : M) := hpos x hne
      have h0 : f x = 0 := hx
      have : Q (x : M) = 0 := by rw [← hf, h0, Q'.map_zero]
      rw [this] at h'
      exact lt_irrefl 0 h'
    have hpos' : (Q'.restrict (LinearMap.range (f.domRestrict W))).PosDef := by
      rintro ⟨y, x, rfl⟩ hy
      show 0 < Q' (f x)
      rw [hf]
      have hx : x ≠ 0 := by
        rintro rfl
        exact hy (by simp)
      exact hpos x hx
    calc sigPos Q = Module.finrank ℝ W := hW.symm
      _ = Module.finrank ℝ (LinearMap.range (f.domRestrict W)) :=
        (LinearMap.finrank_range_of_inj hinj).symm
      _ ≤ sigPos Q' := le_sigPos_of_posDef Q' hpos'
  let I : Submodule ℝ V := A ⊓ (B ⊔ C)
  let K : Submodule ℝ I := (A ⊓ B ⊔ A ⊓ C).comap I.subtype
  let P : Submodule ℝ (A × B) := C.comap (A.subtype.coprod B.subtype)
  let β : LinearMap.BilinForm ℝ P := ω.compl₁₂ (A.subtype ∘ₗ LinearMap.fst ℝ A B ∘ₗ P.subtype)
    (B.subtype ∘ₗ LinearMap.snd ℝ A B ∘ₗ P.subtype)
  have hβ : ∀ p q : P, β p q = ω (p.1.1 : V) (q.1.2 : V) := fun _ _ => rfl
  have hP : ∀ p : P, (p.1.1 : V) + p.1.2 ∈ C := fun p => p.2
  let j : P →ₗ[ℝ] I := LinearMap.codRestrict I (A.subtype ∘ₗ LinearMap.fst ℝ A B ∘ₗ P.subtype)
    fun p => Submodule.mem_inf.2 ⟨p.1.1.2, Submodule.mem_sup.2
      ⟨-(p.1.2 : V), B.neg_mem p.1.2.2, _, hP p, by abel⟩⟩
  let π : P →ₗ[ℝ] I ⧸ K := K.mkQ ∘ₗ j
  have hπ : ∀ p : P, π p = Submodule.Quotient.mk (j p) := fun _ => rfl
  have hj : ∀ p : P, (j p : V) = p.1.1 := fun _ => rfl
  have hlift : ∀ (x : I) (b' : V), b' ∈ B → (x : V) + b' ∈ C →
      ∃ q : P, π q = Submodule.Quotient.mk x ∧ (q.1.1 : V) = x ∧ (q.1.2 : V) = b' := by
    intro x b' hb' hxb'
    refine ⟨⟨(⟨x, (Submodule.mem_inf.1 x.2).1⟩, ⟨b', hb'⟩), hxb'⟩, ?_, rfl, rfl⟩
    rw [hπ]
    congr 1
  have hsurj : Function.Surjective π := by
    intro u
    obtain ⟨x, rfl⟩ := K.mkQ_surjective u
    obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.1 (Submodule.mem_inf.1 x.2).2
    obtain ⟨q, hq, -, -⟩ := hlift x (-b) (B.neg_mem hb) (by
      rw [← hbc]
      simpa using hc)
    exact ⟨q, hq⟩
  have hker : ∀ k : P, π k = 0 → ∀ y : P, β k y = 0 ∧ β y k = 0 := by
    intro k hk y
    rw [hπ, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hk
    obtain ⟨a₁, ha₁, a₂, ha₂, h12⟩ := Submodule.mem_sup.1 hk
    obtain ⟨ha₁A, ha₁B⟩ := Submodule.mem_inf.1 ha₁
    obtain ⟨ha₂A, ha₂C⟩ := Submodule.mem_inf.1 ha₂
    have h12' : a₁ + a₂ = (k.1.1 : V) := h12
    have hk' : a₁ + a₂ + k.1.2 ∈ C := by
      rw [h12']
      exact hP k
    have hy := hP y
    constructor
    · rw [hβ, ← h12']
      have f1 : ω a₁ y.1.2 = 0 := hB _ ha₁B _ y.1.2.2
      have f2 : ω a₂ (y.1.1 + y.1.2) = 0 := hC _ ha₂C _ hy
      have f3 : ω a₂ y.1.1 = 0 := hA _ ha₂A _ y.1.1.2
      simp only [map_add, LinearMap.add_apply] at f2 ⊢
      linarith
    · rw [hβ]
      have f1 : ω y.1.1 a₁ = 0 := hA _ y.1.1.2 _ ha₁A
      have f2 : ω y.1.1 a₂ = 0 := hA _ y.1.1.2 _ ha₂A
      have f3 : ω (y.1.1 + y.1.2) (a₁ + a₂ + k.1.2) = 0 := hC _ hy _ hk'
      have f4 : ω y.1.2 a₁ = 0 := hB _ y.1.2.2 _ ha₁B
      have f5 : ω y.1.2 k.1.2 = 0 := hB _ y.1.2.2 _ k.1.2.2
      have f6 : ω (y.1.1 + y.1.2) a₂ = 0 := hC _ hy _ ha₂C
      simp only [map_add, LinearMap.add_apply] at f3 f6
      linarith
  have hdesc : ∀ p p' q q' : P, π p = π p' → π q = π q' → β p q = β p' q' := by
    intro p p' q q' hp hq
    have h1 := (hker (p - p') (by rw [map_sub, hp, sub_self]) q).1
    have h2 := (hker (q - q') (by rw [map_sub, hq, sub_self]) p').2
    rw [map_sub, LinearMap.sub_apply] at h1
    rw [map_sub] at h2
    linarith
  obtain ⟨g, hg⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  have hπg : ∀ u, π (g u) = u := fun u => LinearMap.congr_fun hg u
  refine ⟨⟨β.compl₁₂ g g, fun a a' b' hb' ha'b' => ?_⟩, fun ψ hψ => ?_⟩
  · obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.1 (Submodule.mem_inf.1 a.2).2
    obtain ⟨p, hp, hpa, -⟩ := hlift a (-b) (B.neg_mem hb) (by
      rw [← hbc]
      simpa using hc)
    obtain ⟨q, hq, -, hqb⟩ := hlift a' b' hb' ha'b'
    rw [LinearMap.compl₁₂_apply, ← hp, ← hq, hdesc _ p _ q (hπg _) (hπg _), hβ, hpa, hqb]
  · have hψπ : ∀ p : P, ψ (π p) (π p) = β p p := by
      intro p
      rw [hπ, hψ (j p) (j p) p.1.2 p.1.2.2 (hP p), hj, hβ]
    have hQ : ∀ p : P, LinearMap.BilinMap.toQuadraticMap ψ (π p) =
        LinearMap.BilinMap.toQuadraticMap β p := hψπ
    have hQ' : ∀ u, LinearMap.BilinMap.toQuadraticMap β (g u) =
        LinearMap.BilinMap.toQuadraticMap ψ u := fun u => by
      rw [← hQ, hπg]
    have hpos : sigPos (LinearMap.BilinMap.toQuadraticMap β) =
        sigPos (LinearMap.BilinMap.toQuadraticMap ψ) :=
      le_antisymm (key _ _ π hQ) (key _ _ g hQ')
    have hneg : sigNeg (LinearMap.BilinMap.toQuadraticMap β) =
        sigNeg (LinearMap.BilinMap.toQuadraticMap ψ) := by
      rw [← sigPos_neg, ← sigPos_neg]
      exact le_antisymm (key _ _ π fun p => congrArg Neg.neg (hQ p))
        (key _ _ g fun u => congrArg Neg.neg (hQ' u))
    unfold LinearMap.BilinForm.wallIndex
    show (sigPos (LinearMap.BilinMap.toQuadraticMap β) : ℤ) -
      sigNeg (LinearMap.BilinMap.toQuadraticMap β) = _
    rw [hpos, hneg]

/-- The positive index does not grow along a pullback. Let `Q` be a real quadratic form on a
finite-dimensional space `N` and `f : M → N` a linear map from a finite-dimensional space `M`.
Then `sigPos (Q ∘ f) ≤ sigPos Q`: a subspace on which `Q ∘ f` is positive definite meets the
kernel of `f` only in `0`, so `f` carries it onto a subspace of the same dimension on which `Q`
is positive definite. This is the step behind Walker's passage from the pairs to the quotient.
See more: Walker, On Witten's 3-manifold invariants (1991), §18, unnumbered (p. 127).
Catalogue: qt-def-wall-s-triple-index. -/
theorem QuadraticMap.sigPos_comp_le {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    (Q : QuadraticForm ℝ N) (f : M →ₗ[ℝ] N) : sigPos (Q.comp f) ≤ sigPos Q := by
  obtain ⟨W, hW, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q.comp f)
  have hinj : Function.Injective (f.domRestrict W) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have h' : 0 < (Q.comp f) (x : M) := hpos x hne
    have h0 : f x = 0 := hx
    rw [QuadraticMap.comp_apply, h0, Q.map_zero] at h'
    exact lt_irrefl 0 h'
  have hpos' : (Q.restrict (LinearMap.range (f.domRestrict W))).PosDef := by
    rintro ⟨y, x, rfl⟩ hy
    show 0 < Q (f x)
    have hx : x ≠ 0 := by
      rintro rfl
      exact hy (by simp)
    exact hpos x hx
  calc sigPos (Q.comp f) = Module.finrank ℝ W := hW.symm
    _ = Module.finrank ℝ (LinearMap.range (f.domRestrict W)) :=
      (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ sigPos Q := le_sigPos_of_posDef Q hpos'

/-- The positive index is unchanged by pullback along a surjective linear map. Let `M` be a
finite-dimensional real space, `f : M → N` a surjective linear map and `Q` a quadratic form on
`N`. Then `sigPos (Q ∘ f) = sigPos Q`. (`N` is then finite-dimensional; without finiteness of
`M` the statement fails, since Mathlib's `sigPos` is `0` on an infinite-dimensional space.)
See more: Walker, On Witten's 3-manifold invariants (1991), §18, unnumbered (p. 127).
Catalogue: qt-def-wall-s-triple-index. -/
theorem QuadraticMap.sigPos_comp_of_surjective {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N] (Q : QuadraticForm ℝ N)
    {f : M →ₗ[ℝ] N} (hf : Function.Surjective f) : sigPos (Q.comp f) = sigPos Q := by
  have : FiniteDimensional ℝ N := Module.Finite.of_surjective f hf
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  have hQ : (Q.comp f).comp g = Q := QuadraticMap.ext fun u => by
    show Q (f (g u)) = Q u
    rw [show f (g u) = u from LinearMap.congr_fun hg u]
  refine le_antisymm (QuadraticMap.sigPos_comp_le Q f) ?_
  calc sigPos Q = sigPos ((Q.comp f).comp g) := by rw [hQ]
    _ ≤ sigPos (Q.comp f) := QuadraticMap.sigPos_comp_le (Q.comp f) g

/-- The negative index is unchanged by pullback along a surjective linear map. Let `M` be a
finite-dimensional real space, `f : M → N` a surjective linear map and `Q` a quadratic form on
`N`. Then `sigNeg (Q ∘ f) = sigNeg Q`; with the positive index, the signature of `Q ∘ f` is the
signature of `Q`.
See more: Walker, On Witten's 3-manifold invariants (1991), §18, unnumbered (p. 127).
Catalogue: qt-def-wall-s-triple-index. -/
theorem QuadraticMap.sigNeg_comp_of_surjective {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N] (Q : QuadraticForm ℝ N)
    {f : M →ₗ[ℝ] N} (hf : Function.Surjective f) : sigNeg (Q.comp f) = sigNeg Q := by
  have hneg : -(Q.comp f) = (-Q).comp f := QuadraticMap.ext fun _ => rfl
  rw [← sigPos_neg, ← sigPos_neg, hneg]
  exact QuadraticMap.sigPos_comp_of_surjective (-Q) hf

/-- The form of the pairs is the pullback of the form on the quotient. Let `V` be any real space
and `A`, `B`, `C` subspaces, and let `ψ` be a bilinear form on
`U = A ∩ (B + C) / ((A ∩ B) + (A ∩ C))` with `ψ([a], [a′]) = ω(a, b′)` whenever `b′ ∈ B` and
`a′ + b′ ∈ C`. On the pairs `P = {(a, b) ∈ A × B | a + b ∈ C}` let `β` be the form
`((a, b), (a′, b′)) ↦ ω(a, b′)`, whose signature is `ω.wallIndex A B C`. Then the map `P → U`,
`(a, b) ↦ [a]`, is linear and surjective, and `β` is the pullback of `ψ` along it. For `A`, `B`,
`C` isotropic for `ω` such a `ψ` exists; this statement uses neither isotropy nor antisymmetry.
See more: Walker, On Witten's 3-manifold invariants (1991), §18, unnumbered (p. 127).
Catalogue: qt-def-wall-s-triple-index. -/
theorem LinearMap.BilinForm.wallIndex_pairForm_eq_comp_tripleForm {V : Type u} [AddCommGroup V]
    [Module ℝ V] {ω : LinearMap.BilinForm ℝ V} {A B C : Submodule ℝ V}
    (ψ : LinearMap.BilinForm ℝ
        (↥(A ⊓ (B ⊔ C)) ⧸ (A ⊓ B ⊔ A ⊓ C).comap (A ⊓ (B ⊔ C)).subtype))
    (hψ : ∀ (a a' : ↥(A ⊓ (B ⊔ C))) (b' : V), b' ∈ B → (a' : V) + b' ∈ C →
        ψ (Submodule.Quotient.mk a) (Submodule.Quotient.mk a') = ω a b') :
    ∃ π : ↥(C.comap (A.subtype.coprod B.subtype)) →ₗ[ℝ]
        ↥(A ⊓ (B ⊔ C)) ⧸ (A ⊓ B ⊔ A ⊓ C).comap (A ⊓ (B ⊔ C)).subtype,
      Function.Surjective π ∧
      (∀ p : ↥(C.comap (A.subtype.coprod B.subtype)),
        ∃ x : ↥(A ⊓ (B ⊔ C)), (x : V) = (p.1.1 : V) ∧ π p = Submodule.Quotient.mk x) ∧
      ψ.compl₁₂ π π = ω.compl₁₂
        (A.subtype ∘ₗ LinearMap.fst ℝ A B ∘ₗ (C.comap (A.subtype.coprod B.subtype)).subtype)
        (B.subtype ∘ₗ LinearMap.snd ℝ A B ∘ₗ (C.comap (A.subtype.coprod B.subtype)).subtype) := by
  let I : Submodule ℝ V := A ⊓ (B ⊔ C)
  let K : Submodule ℝ I := (A ⊓ B ⊔ A ⊓ C).comap I.subtype
  let P : Submodule ℝ (A × B) := C.comap (A.subtype.coprod B.subtype)
  have hP : ∀ p : P, (p.1.1 : V) + p.1.2 ∈ C := fun p => p.2
  let j : P →ₗ[ℝ] I := LinearMap.codRestrict I (A.subtype ∘ₗ LinearMap.fst ℝ A B ∘ₗ P.subtype)
    fun p => Submodule.mem_inf.2 ⟨p.1.1.2, Submodule.mem_sup.2
      ⟨-(p.1.2 : V), B.neg_mem p.1.2.2, _, hP p, by abel⟩⟩
  let π : P →ₗ[ℝ] I ⧸ K := K.mkQ ∘ₗ j
  refine ⟨π, fun u => ?_, fun p => ⟨j p, rfl, rfl⟩, ?_⟩
  · obtain ⟨x, rfl⟩ := K.mkQ_surjective u
    obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.1 (Submodule.mem_inf.1 x.2).2
    have hxb : (x : V) + -b ∈ C := by
      rw [← hbc]
      simpa using hc
    exact ⟨⟨(⟨x, (Submodule.mem_inf.1 x.2).1⟩, ⟨-b, B.neg_mem hb⟩), hxb⟩, rfl⟩
  · refine LinearMap.ext fun p => LinearMap.ext fun q => ?_
    exact hψ (j p) (j q) q.1.2 q.1.2.2 (hP q)

/-- Walker's form on the quotient exists in every dimension. Let `V` be any real space (not
necessarily finite-dimensional) and `A`, `B`, `C` subspaces, each isotropic for `ω`. Then there
is a bilinear form `ψ` on `U = A ∩ (B + C) / ((A ∩ B) + (A ∩ C))` with `ψ([a], [a′]) = ω(a, b′)`
whenever `b′ ∈ B` and `a′ + b′ ∈ C` (that is, `a′ + b′ + c′ = 0` with `c′ ∈ C`): the value does
not depend on the representatives. Antisymmetry of `ω` is not used.
See more: Walker, On Witten's 3-manifold invariants (1991), §18, unnumbered (p. 127).
Catalogue: qt-def-wall-s-triple-index. -/
theorem LinearMap.BilinForm.exists_tripleForm {V : Type u} [AddCommGroup V] [Module ℝ V]
    {ω : LinearMap.BilinForm ℝ V} {A B C : Submodule ℝ V}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0) (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) :
    ∃ ψ : LinearMap.BilinForm ℝ
        (↥(A ⊓ (B ⊔ C)) ⧸ (A ⊓ B ⊔ A ⊓ C).comap (A ⊓ (B ⊔ C)).subtype),
      ∀ (a a' : ↥(A ⊓ (B ⊔ C))) (b' : V), b' ∈ B → (a' : V) + b' ∈ C →
        ψ (Submodule.Quotient.mk a) (Submodule.Quotient.mk a') = ω a b' := by
  let I : Submodule ℝ V := A ⊓ (B ⊔ C)
  let K : Submodule ℝ I := (A ⊓ B ⊔ A ⊓ C).comap I.subtype
  let P : Submodule ℝ (A × B) := C.comap (A.subtype.coprod B.subtype)
  let β : LinearMap.BilinForm ℝ P := ω.compl₁₂ (A.subtype ∘ₗ LinearMap.fst ℝ A B ∘ₗ P.subtype)
    (B.subtype ∘ₗ LinearMap.snd ℝ A B ∘ₗ P.subtype)
  have hβ : ∀ p q : P, β p q = ω (p.1.1 : V) (q.1.2 : V) := fun _ _ => rfl
  have hP : ∀ p : P, (p.1.1 : V) + p.1.2 ∈ C := fun p => p.2
  let j : P →ₗ[ℝ] I := LinearMap.codRestrict I (A.subtype ∘ₗ LinearMap.fst ℝ A B ∘ₗ P.subtype)
    fun p => Submodule.mem_inf.2 ⟨p.1.1.2, Submodule.mem_sup.2
      ⟨-(p.1.2 : V), B.neg_mem p.1.2.2, _, hP p, by abel⟩⟩
  let π : P →ₗ[ℝ] I ⧸ K := K.mkQ ∘ₗ j
  have hπ : ∀ p : P, π p = Submodule.Quotient.mk (j p) := fun _ => rfl
  have hlift : ∀ (x : I) (b' : V), b' ∈ B → (x : V) + b' ∈ C →
      ∃ q : P, π q = Submodule.Quotient.mk x ∧ (q.1.1 : V) = x ∧ (q.1.2 : V) = b' := by
    intro x b' hb' hxb'
    refine ⟨⟨(⟨x, (Submodule.mem_inf.1 x.2).1⟩, ⟨b', hb'⟩), hxb'⟩, ?_, rfl, rfl⟩
    rw [hπ]
    congr 1
  have hsurj : Function.Surjective π := by
    intro u
    obtain ⟨x, rfl⟩ := K.mkQ_surjective u
    obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.1 (Submodule.mem_inf.1 x.2).2
    obtain ⟨q, hq, -, -⟩ := hlift x (-b) (B.neg_mem hb) (by
      rw [← hbc]
      simpa using hc)
    exact ⟨q, hq⟩
  have hker : ∀ k : P, π k = 0 → ∀ y : P, β k y = 0 ∧ β y k = 0 := by
    intro k hk y
    rw [hπ, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hk
    obtain ⟨a₁, ha₁, a₂, ha₂, h12⟩ := Submodule.mem_sup.1 hk
    obtain ⟨ha₁A, ha₁B⟩ := Submodule.mem_inf.1 ha₁
    obtain ⟨ha₂A, ha₂C⟩ := Submodule.mem_inf.1 ha₂
    have h12' : a₁ + a₂ = (k.1.1 : V) := h12
    have hk' : a₁ + a₂ + k.1.2 ∈ C := by
      rw [h12']
      exact hP k
    have hy := hP y
    constructor
    · rw [hβ, ← h12']
      have f1 : ω a₁ y.1.2 = 0 := hB _ ha₁B _ y.1.2.2
      have f2 : ω a₂ (y.1.1 + y.1.2) = 0 := hC _ ha₂C _ hy
      have f3 : ω a₂ y.1.1 = 0 := hA _ ha₂A _ y.1.1.2
      simp only [map_add, LinearMap.add_apply] at f2 ⊢
      linarith
    · rw [hβ]
      have f1 : ω y.1.1 a₁ = 0 := hA _ y.1.1.2 _ ha₁A
      have f2 : ω y.1.1 a₂ = 0 := hA _ y.1.1.2 _ ha₂A
      have f3 : ω (y.1.1 + y.1.2) (a₁ + a₂ + k.1.2) = 0 := hC _ hy _ hk'
      have f4 : ω y.1.2 a₁ = 0 := hB _ y.1.2.2 _ ha₁B
      have f5 : ω y.1.2 k.1.2 = 0 := hB _ y.1.2.2 _ k.1.2.2
      have f6 : ω (y.1.1 + y.1.2) a₂ = 0 := hC _ hy _ ha₂C
      simp only [map_add, LinearMap.add_apply] at f3 f6
      linarith
  have hdesc : ∀ p p' q q' : P, π p = π p' → π q = π q' → β p q = β p' q' := by
    intro p p' q q' hp hq
    have h1 := (hker (p - p') (by rw [map_sub, hp, sub_self]) q).1
    have h2 := (hker (q - q') (by rw [map_sub, hq, sub_self]) p').2
    rw [map_sub, LinearMap.sub_apply] at h1
    rw [map_sub] at h2
    linarith
  obtain ⟨g, hg⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  have hπg : ∀ u, π (g u) = u := fun u => LinearMap.congr_fun hg u
  refine ⟨β.compl₁₂ g g, fun a a' b' hb' ha'b' => ?_⟩
  obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.1 (Submodule.mem_inf.1 a.2).2
  obtain ⟨p, hp, hpa, -⟩ := hlift a (-b) (B.neg_mem hb) (by
    rw [← hbc]
    simpa using hc)
  obtain ⟨q, hq, -, hqb⟩ := hlift a' b' hb' ha'b'
  rw [LinearMap.compl₁₂_apply, ← hp, ← hq, hdesc _ p _ q (hπg _) (hπg _), hβ, hpa, hqb]

/-- Wall's index is the signature of the form on the quotient whenever the pairs are
finite-dimensional. Let `V` be any real space (not necessarily finite-dimensional) and `A`, `B`,
`C` subspaces, each isotropic for `ω`, such that the space of pairs
`P = {(a, b) ∈ A × B | a + b ∈ C}` is finite-dimensional (then so is its quotient
`U = A ∩ (B + C) / ((A ∩ B) + (A ∩ C))`). Then there is a bilinear form `ψ` on `U` with
`ψ([a], [a′]) = ω(a, b′)` whenever `b′ ∈ B` and `a′ + b′ ∈ C`, and for every such `ψ` the
index `ω.wallIndex A B C` equals `sigPos ψ - sigNeg ψ`: the form of the pairs is the pullback of
`ψ` along the surjection `(a, b) ↦ [a]`, and neither count changes under such a pullback. This
is the regime of Walker's §18 (`ω` antisymmetric, `A`, `B`, `C` isotropic) with antisymmetry not
used. Finiteness of `U` alone does not suffice: when `P` is infinite-dimensional the index is
`0` whatever `ψ` is.
See more: Walker, On Witten's 3-manifold invariants (1991), §18, unnumbered (p. 127).
Catalogue: qt-def-wall-s-triple-index. -/
theorem LinearMap.BilinForm.wallIndex_eq_signature_tripleForm_of_finiteDimensional_pairs
    {V : Type u} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
    {A B C : Submodule ℝ V} [FiniteDimensional ℝ ↥(C.comap (A.subtype.coprod B.subtype))]
    (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0) (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) :
    (∃ ψ : LinearMap.BilinForm ℝ
        (↥(A ⊓ (B ⊔ C)) ⧸ (A ⊓ B ⊔ A ⊓ C).comap (A ⊓ (B ⊔ C)).subtype),
      ∀ (a a' : ↥(A ⊓ (B ⊔ C))) (b' : V), b' ∈ B → (a' : V) + b' ∈ C →
        ψ (Submodule.Quotient.mk a) (Submodule.Quotient.mk a') = ω a b') ∧
    ∀ ψ : LinearMap.BilinForm ℝ
        (↥(A ⊓ (B ⊔ C)) ⧸ (A ⊓ B ⊔ A ⊓ C).comap (A ⊓ (B ⊔ C)).subtype),
      (∀ (a a' : ↥(A ⊓ (B ⊔ C))) (b' : V), b' ∈ B → (a' : V) + b' ∈ C →
        ψ (Submodule.Quotient.mk a) (Submodule.Quotient.mk a') = ω a b') →
      ω.wallIndex A B C = (sigPos (LinearMap.BilinMap.toQuadraticMap ψ) : ℤ) -
        sigNeg (LinearMap.BilinMap.toQuadraticMap ψ) := by
  refine ⟨LinearMap.BilinForm.exists_tripleForm hA hB hC, fun ψ hψ => ?_⟩
  obtain ⟨π', hπ'surj, -, hcomp⟩ :=
    LinearMap.BilinForm.wallIndex_pairForm_eq_comp_tripleForm ψ hψ
  let P : Submodule ℝ (A × B) := C.comap (A.subtype.coprod B.subtype)
  let β : LinearMap.BilinForm ℝ P := ω.compl₁₂ (A.subtype ∘ₗ LinearMap.fst ℝ A B ∘ₗ P.subtype)
    (B.subtype ∘ₗ LinearMap.snd ℝ A B ∘ₗ P.subtype)
  have hcomp' : ψ.compl₁₂ π' π' = β := hcomp
  unfold LinearMap.BilinForm.wallIndex
  show (sigPos (LinearMap.BilinMap.toQuadraticMap β) : ℤ) -
    sigNeg (LinearMap.BilinMap.toQuadraticMap β) = _
  rw [← hcomp', LinearMap.BilinMap.toQuadraticMap_comp_same,
    QuadraticMap.sigPos_comp_of_surjective _ hπ'surj,
    QuadraticMap.sigNeg_comp_of_surjective _ hπ'surj]

/-- Wall's index is `0` when the space of pairs is infinite-dimensional. For any bilinear form
`ω` on a real space `V` and subspaces `A`, `B`, `C` such that `P = {(a, b) ∈ A × B | a + b ∈ C}`
is not finite-dimensional, Mathlib's `sigPos` and `sigNeg` on `P` are both `0`, so
`ω.wallIndex A B C = 0`. This is the value of the index outside the finite-dimensional regime,
also when `U = A ∩ (B + C) / ((A ∩ B) + (A ∩ C))` is finite-dimensional.
See more: Walker, On Witten's 3-manifold invariants (1991), §18, unnumbered (p. 127).
Catalogue: qt-def-wall-s-triple-index. -/
theorem LinearMap.BilinForm.wallIndex_eq_zero_of_not_finiteDimensional_pairs {V : Type u}
    [AddCommGroup V] [Module ℝ V] (ω : LinearMap.BilinForm ℝ V) (A B C : Submodule ℝ V)
    (h : ¬ FiniteDimensional ℝ ↥(C.comap (A.subtype.coprod B.subtype))) :
    ω.wallIndex A B C = 0 := by
  let P : Submodule ℝ (A × B) := C.comap (A.subtype.coprod B.subtype)
  let β : LinearMap.BilinForm ℝ P := ω.compl₁₂ (A.subtype ∘ₗ LinearMap.fst ℝ A B ∘ₗ P.subtype)
    (B.subtype ∘ₗ LinearMap.snd ℝ A B ∘ₗ P.subtype)
  have h0 : Module.finrank ℝ P = 0 := Module.finrank_of_not_finite h
  have hp : sigPos (LinearMap.BilinMap.toQuadraticMap β) = 0 := by
    have := sigPos_le_finrank (LinearMap.BilinMap.toQuadraticMap β)
    rw [h0] at this
    omega
  have hn : sigNeg (LinearMap.BilinMap.toQuadraticMap β) = 0 := by
    have := sigPos_le_finrank (-LinearMap.BilinMap.toQuadraticMap β)
    rw [h0, sigPos_neg] at this
    omega
  unfold LinearMap.BilinForm.wallIndex
  show (sigPos (LinearMap.BilinMap.toQuadraticMap β) : ℤ) -
    sigNeg (LinearMap.BilinMap.toQuadraticMap β) = 0
  rw [hp, hn]
  rfl

/-- Finiteness of the quotient alone does not give the agreement. On `V = ℝ × ℝ × (ℕ → ℝ)` take
the alternating form `ω((x, y, w), (x′, y′, w′)) = x y′ - y x′` and the isotropic subspaces
`A = {y = 0}`, `B = {x = 0}`, `C = {x = y, w = 0}`. Then `U = A ∩ (B + C) / ((A ∩ B) + (A ∩ C))`
is finite-dimensional (it is a line), there is a form `ψ` on `U` with `ψ([a], [a′]) = ω(a, b′)`
whenever `b′ ∈ B` and `a′ + b′ ∈ C`, and its signature is `1`; but the pairs `(a, b)` with
`a + b ∈ C` contain every `((0, 0, w), (0, 0, -w))`, so they are infinite-dimensional and
`ω.wallIndex A B C = 0`. So `ω` alternating, `A`, `B`, `C` isotropic and `U` finite-dimensional
do not give `ω.wallIndex A B C = sign ψ`; finiteness of the pairs does.
See more: Walker, On Witten's 3-manifold invariants (1991), §18, unnumbered (p. 127).
Catalogue: qt-def-wall-s-triple-index. -/
theorem LinearMap.BilinForm.exists_wallIndex_ne_signature_tripleForm :
    ∃ (ω : LinearMap.BilinForm ℝ (ℝ × ℝ × (ℕ → ℝ)))
      (A B C : Submodule ℝ (ℝ × ℝ × (ℕ → ℝ))),
      (∀ x, ω x x = 0) ∧ (∀ x ∈ A, ∀ y ∈ A, ω x y = 0) ∧ (∀ x ∈ B, ∀ y ∈ B, ω x y = 0) ∧
      (∀ x ∈ C, ∀ y ∈ C, ω x y = 0) ∧
      FiniteDimensional ℝ (↥(A ⊓ (B ⊔ C)) ⧸ (A ⊓ B ⊔ A ⊓ C).comap (A ⊓ (B ⊔ C)).subtype) ∧
      ∃ ψ : LinearMap.BilinForm ℝ
          (↥(A ⊓ (B ⊔ C)) ⧸ (A ⊓ B ⊔ A ⊓ C).comap (A ⊓ (B ⊔ C)).subtype),
        (∀ (a a' : ↥(A ⊓ (B ⊔ C))) (b' : ℝ × ℝ × (ℕ → ℝ)), b' ∈ B →
          (a' : ℝ × ℝ × (ℕ → ℝ)) + b' ∈ C →
          ψ (Submodule.Quotient.mk a) (Submodule.Quotient.mk a') = ω a b') ∧
        ω.wallIndex A B C ≠ (sigPos (LinearMap.BilinMap.toQuadraticMap ψ) : ℤ) -
          sigNeg (LinearMap.BilinMap.toQuadraticMap ψ) := by
  let ω : LinearMap.BilinForm ℝ (ℝ × ℝ × (ℕ → ℝ)) :=
    LinearMap.mk₂ ℝ (fun x y => x.1 * y.2.1 - x.2.1 * y.1)
      (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add]; ring)
      (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add]; ring)
      (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
  have hω : ∀ x y, ω x y = x.1 * y.2.1 - x.2.1 * y.1 := fun _ _ => rfl
  let fx : (ℝ × ℝ × (ℕ → ℝ)) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (ℝ × (ℕ → ℝ))
  let fy : (ℝ × ℝ × (ℕ → ℝ)) →ₗ[ℝ] ℝ :=
    LinearMap.fst ℝ ℝ (ℕ → ℝ) ∘ₗ LinearMap.snd ℝ ℝ (ℝ × (ℕ → ℝ))
  let fw : (ℝ × ℝ × (ℕ → ℝ)) →ₗ[ℝ] (ℕ → ℝ) :=
    LinearMap.snd ℝ ℝ (ℕ → ℝ) ∘ₗ LinearMap.snd ℝ ℝ (ℝ × (ℕ → ℝ))
  let A : Submodule ℝ (ℝ × ℝ × (ℕ → ℝ)) := LinearMap.ker fy
  let B : Submodule ℝ (ℝ × ℝ × (ℕ → ℝ)) := LinearMap.ker fx
  let C : Submodule ℝ (ℝ × ℝ × (ℕ → ℝ)) := LinearMap.ker ((fx - fy).prod fw)
  have hA : ∀ x, x ∈ A ↔ x.2.1 = 0 := fun _ => LinearMap.mem_ker
  have hB : ∀ x, x ∈ B ↔ x.1 = 0 := fun _ => LinearMap.mem_ker
  have hC : ∀ x, x ∈ C ↔ x.1 - x.2.1 = 0 ∧ x.2.2 = 0 := fun x => by
    rw [LinearMap.mem_ker, LinearMap.prod_apply]
    exact Prod.mk_eq_zero
  have hAiso : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0 := fun x hx y hy => by
    rw [hω, (hA x).1 hx, (hA y).1 hy]
    ring
  have hBiso : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0 := fun x hx y hy => by
    rw [hω, (hB x).1 hx, (hB y).1 hy]
    ring
  have hCiso : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0 := fun x hx y hy => by
    rw [hω, sub_eq_zero.1 ((hC x).1 hx).1, sub_eq_zero.1 ((hC y).1 hy).1]
    ring
  let I : Submodule ℝ (ℝ × ℝ × (ℕ → ℝ)) := A ⊓ (B ⊔ C)
  let K : Submodule ℝ I := (A ⊓ B ⊔ A ⊓ C).comap I.subtype
  have hmemI : ∀ t : ℝ, LinearMap.inl ℝ ℝ (ℝ × (ℕ → ℝ)) t ∈ I := fun t =>
    Submodule.mem_inf.2 ⟨(hA _).2 rfl, Submodule.mem_sup.2
      ⟨(0, -t, 0), (hB _).2 rfl, (t, t, 0), (hC _).2 ⟨sub_self t, rfl⟩, by simp⟩⟩
  let s : ℝ →ₗ[ℝ] I ⧸ K :=
    K.mkQ ∘ₗ LinearMap.codRestrict I (LinearMap.inl ℝ ℝ (ℝ × (ℕ → ℝ))) hmemI
  have hs : Function.Surjective s := by
    intro u
    obtain ⟨x, rfl⟩ := K.mkQ_surjective u
    refine ⟨(x : ℝ × ℝ × (ℕ → ℝ)).1, ?_⟩
    show K.mkQ _ = K.mkQ x
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap]
    apply Submodule.mem_sup_left
    have hx2 : (x : ℝ × ℝ × (ℕ → ℝ)).2.1 = 0 := (hA _).1 (Submodule.mem_inf.1 x.2).1
    refine Submodule.mem_inf.2 ⟨(hA _).2 ?_, (hB _).2 ?_⟩
    · simp [hx2]
    · simp
  have hU : FiniteDimensional ℝ (I ⧸ K) := Module.Finite.of_surjective s hs
  have hPinf : ¬ FiniteDimensional ℝ ↥(C.comap (A.subtype.coprod B.subtype)) := by
    intro hfin
    let q : ↥(C.comap (A.subtype.coprod B.subtype)) →ₗ[ℝ] (ℕ → ℝ) :=
      fw ∘ₗ A.subtype ∘ₗ LinearMap.fst ℝ A B ∘ₗ (C.comap (A.subtype.coprod B.subtype)).subtype
    have hq : Function.Surjective q := by
      intro w
      refine ⟨⟨(⟨(0, 0, w), (hA _).2 rfl⟩, ⟨(0, 0, -w), (hB _).2 rfl⟩),
        Submodule.mem_comap.2 ((hC _).2 ⟨by simp, by simp⟩)⟩, rfl⟩
    have hW : Module.Finite ℝ (ℕ → ℝ) := Module.Finite.of_surjective q hq
    exact Module.not_finite_of_infinite_basis (Finsupp.basisSingleOne (ι := ℕ) (R := ℝ))
      (Module.Finite.of_injective (Finsupp.lcoeFun (R := ℝ) (α := ℕ) (M := ℝ))
        DFunLike.coe_injective)
  obtain ⟨ψ, hψ⟩ := LinearMap.BilinForm.exists_tripleForm hAiso hBiso hCiso
  let a₀ : I := ⟨LinearMap.inl ℝ ℝ (ℝ × (ℕ → ℝ)) 1, hmemI 1⟩
  let u₀ : I ⧸ K := Submodule.Quotient.mk a₀
  have hu₀ : ψ u₀ u₀ = 1 := by
    refine (hψ a₀ a₀ (0, 1, 0) ((hB _).2 rfl) ((hC _).2 ⟨by simp [a₀], by simp [a₀]⟩)).trans ?_
    rw [hω]
    simp [a₀]
  have hu₀ne : u₀ ≠ 0 := fun h => by
    rw [h] at hu₀
    simp at hu₀
  have hposdef : ((LinearMap.BilinMap.toQuadraticMap ψ).restrict
      (Submodule.span ℝ {u₀})).PosDef := by
    rintro ⟨v, hv⟩ hne
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    have hc : c ≠ 0 := by
      rintro rfl
      exact hne (by simp)
    have hcc : ψ (c • u₀) (c • u₀) = c * c := by simp [hu₀]
    show 0 < ψ (c • u₀) (c • u₀)
    rw [hcc]
    exact mul_self_pos.2 hc
  have hpos1 : 1 ≤ sigPos (LinearMap.BilinMap.toQuadraticMap ψ) := by
    have := le_sigPos_of_posDef (LinearMap.BilinMap.toQuadraticMap ψ) hposdef
    rwa [finrank_span_singleton hu₀ne] at this
  have hfin1 : Module.finrank ℝ
      (↥(A ⊓ (B ⊔ C)) ⧸ (A ⊓ B ⊔ A ⊓ C).comap (A ⊓ (B ⊔ C)).subtype) ≤ 1 := by
    have := LinearMap.finrank_le_finrank_of_surjective hs
    rwa [Module.finrank_self] at this
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical
    (Q := LinearMap.BilinMap.toQuadraticMap ψ)
  have hpos : sigPos (LinearMap.BilinMap.toQuadraticMap ψ) = 1 := by omega
  have hneg : sigNeg (LinearMap.BilinMap.toQuadraticMap ψ) = 0 := by omega
  refine ⟨ω, A, B, C, fun x => by rw [hω]; ring, hAiso, hBiso, hCiso, hU, ψ, hψ, ?_⟩
  rw [LinearMap.BilinForm.wallIndex_eq_zero_of_not_finiteDimensional_pairs ω A B C hPinf, hpos,
    hneg]
  norm_num
