import Canon.Topology.Knot.Khovanov.LeeInvariance

open scoped TensorProduct DirectSum

noncomputable section

universe u

namespace Khovanov.Lee.Sanity

variable {R : Type u} [CommRing R] {X : Type u} [Fintype X] [DecidableEq X]
  {res res' : (X → Bool) → Set (ℝ × ℝ)} [∀ J, Fintype (ConnectedComponents (res J))]
  [∀ J, Fintype (ConnectedComponents (res' J))]
  {edge : ∀ J x, J x = false →
    CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true)}
  {edge₂ : ∀ J x, J x = false →
    CubeModule R res' J →ₗ[R] CubeModule R res' (Function.update J x true)}
  {C : CubeComplex R res edge} {C' : CubeComplex R res' edge₂} {o n : ℤ}

omit [DecidableEq X] [∀ J, Fintype (ConnectedComponents (res J))] in
/-- `facePart P` on a chain at one vertex `J`: itself if `P J`, zero otherwise. -/
theorem facePart_lof (P : (X → Bool) → Prop) [DecidablePred P] (J : Vertex X o n)
    (v : CubeModule R res J.1) :
    facePart res P o n (DirectSum.lof R _ (fun J : Vertex X o n => CubeModule R res J.1) J v) =
      if P J.1 then DirectSum.lof R _ (fun J : Vertex X o n => CubeModule R res J.1) J v
      else 0 := by
  split_ifs with h
  · exact DFinsupp.filter_single_pos (β := fun J : Vertex X o n => CubeModule R res J.1)
      (p := fun J : Vertex X o n => P J.1) J v h
  · exact DFinsupp.filter_single_neg (β := fun J : Vertex X o n => CubeModule R res J.1)
      (p := fun J : Vertex X o n => P J.1) J v h

omit [DecidableEq X] [∀ J, Fintype (ConnectedComponents (res J))] in
/-- `facePart P` is the identity on a chain at a vertex of the face `P`. -/
theorem facePart_lof_of_mem (P : (X → Bool) → Prop) [DecidablePred P] (J : Vertex X o n)
    (hJ : P J.1) (v : CubeModule R res J.1) :
    facePart res P o n (DirectSum.lof R _ (fun J : Vertex X o n => CubeModule R res J.1) J v) =
      DirectSum.lof R _ (fun J : Vertex X o n => CubeModule R res J.1) J v := by
  rw [facePart_lof, if_pos hJ]

omit [DecidableEq X] [∀ J, Fintype (ConnectedComponents (res J))] in
/-- `facePart P` kills a chain at a vertex off the face `P`. -/
theorem facePart_lof_of_not_mem (P : (X → Bool) → Prop) [DecidablePred P] (J : Vertex X o n)
    (hJ : ¬P J.1) (v : CubeModule R res J.1) :
    facePart res P o n (DirectSum.lof R _ (fun J : Vertex X o n => CubeModule R res J.1) J v) =
      0 := by
  rw [facePart_lof, if_neg hJ]

omit [DecidableEq X] [∀ J, Fintype (ConnectedComponents (res J))] in
/-- `facePart P ∘ facePart Q = facePart (P ∧ Q)`. -/
theorem facePart_comp (P Q : (X → Bool) → Prop) [DecidablePred P] [DecidablePred Q] :
    facePart res P o n ∘ₗ facePart res Q o n = facePart (R := R) res (fun J => P J ∧ Q J) o n := by
  apply DirectSum.linearMap_ext R; intro J; apply LinearMap.ext; intro v
  simp only [LinearMap.comp_apply, facePart_lof]
  by_cases hQ : Q J.1 <;> by_cases hP : P J.1 <;>
    simp only [hP, hQ, ↓reduceIte, map_zero, facePart_lof, and_self, and_false, false_and]

omit [DecidableEq X] [∀ J, Fintype (ConnectedComponents (res J))] in
/-- The part on an empty face is zero. -/
theorem facePart_eq_zero (P : (X → Bool) → Prop) [DecidablePred P] (h : ∀ J, ¬P J) :
    facePart (R := R) res P o n = 0 := by
  apply DirectSum.linearMap_ext R; intro J; apply LinearMap.ext; intro v
  rw [LinearMap.comp_apply, facePart_lof, if_neg (h J.1), LinearMap.zero_comp,
    LinearMap.zero_apply]

variable (p q c : X)

open Classical in
/-- `ι` inserts `1` on the circle with the sign `-(-1)^{s}` of the edge `∗010 → ∗110`, so that
`d′_{010→110} ∘ ι = -id` (the sign that makes `X₁` a subcomplex). -/
theorem birthMap_lof (P : (X → Bool) → Prop) [DecidablePred P] (f : ∀ J, P J →
    ConnectedComponents (res J) → ConnectedComponents (res (Function.update J p false)))
    (J : Vertex X o (n + 1)) (h : P J.1 ∧ J.1 p = true) (u : CubeModule R res J.1)
    (hv : ((Finset.univ.filter fun y => Function.update J.1 p false y = true).card : ℤ) - o =
      n) :
    birthMap C p P f o n (DirectSum.lof R _ (fun J : Vertex X o (n + 1) => CubeModule R res J.1)
        J u) =
      (-((C.sign (Function.update J.1 p false) p : ℤ) : R)) •
        DirectSum.lof R _ (fun J : Vertex X o n => CubeModule R res J.1)
          ⟨Function.update J.1 p false, hv⟩ (Khovanov.mulAlong R (f J.1 h.1) u) := by
  simp only [birthMap, DirectSum.toModule_lof, dif_pos h]
  rfl

/-- `ι` is zero off the face `∗110`. -/
theorem birthMap_lof_of_not (P : (X → Bool) → Prop) [DecidablePred P] (f : ∀ J, P J →
    ConnectedComponents (res J) → ConnectedComponents (res (Function.update J p false)))
    (J : Vertex X o (n + 1)) (h : ¬(P J.1 ∧ J.1 p = true)) (u : CubeModule R res J.1) :
    birthMap C p P f o n (DirectSum.lof R _ (fun J : Vertex X o (n + 1) => CubeModule R res J.1)
        J u) = 0 := by
  simp only [birthMap, DirectSum.toModule_lof, dif_neg h, LinearMap.zero_apply]

variable (L : LeeCube C) (f : ∀ J, (J p = true ∧ J q = true ∧ J c = false) →
    ConnectedComponents (res J) → ConnectedComponents (res (Function.update J p false)))

/-- `β′` vanishes on its target face `∗010` (so `β′ ∘ β′ = 0`): it is defined on `∗100` only. -/
theorem beta_lof_of_target (J : Vertex X o n) (hJ : J.1 p = false) (v : CubeModule R res J.1) :
    L.beta p q c f o n (DirectSum.lof R _ (fun J : Vertex X o n => CubeModule R res J.1) J v) =
      0 := by
  simp only [LeeCube.beta, LinearMap.comp_apply, facePart_lof, hJ, Bool.false_eq_true,
    false_and, ↓reduceIte, map_zero]

/-- `ι` lands in the face `∗010` (for `p ≠ q`). -/
theorem facePart_comp_birthMap (hpq : p ≠ q) :
    facePart res (fun J => J p = false ∧ J q = true ∧ J c = false) o n ∘ₗ
        birthMap C p (fun J => J p = true ∧ J q = true ∧ J c = false) f o n =
      birthMap C p (fun J => J p = true ∧ J q = true ∧ J c = false) f o n := by
  apply DirectSum.linearMap_ext R; intro J; apply LinearMap.ext; intro u
  simp only [LinearMap.comp_apply, birthMap, DirectSum.toModule_lof]
  split_ifs with h
  · rw [LinearMap.smul_apply, map_smul, LinearMap.comp_apply, facePart_lof, if_pos]
    refine ⟨Function.update_self _ _ _, (Function.update_of_ne hpq.symm _ _).trans h.1.2.1, ?_⟩
    show Function.update J.1 p false c = false
    rw [Function.update_apply]
    split_ifs
    · rfl
    · exact h.1.2.2
  · rw [LinearMap.zero_apply, map_zero]

/-- `β′` lands in `CKh′(L(∗010))`. -/
theorem facePart_comp_beta (hpq : p ≠ q) :
    facePart res (fun J => J p = false ∧ J q = true ∧ J c = false) o n ∘ₗ L.beta p q c f o n =
      L.beta p q c f o n := by
  rw [LeeCube.beta, ← LinearMap.comp_assoc, facePart_comp_birthMap p q c f hpq]

/-- `CKh′(L(∗1)) ⊆ X₁`. -/
theorem lof_mem_summandOne_of_face (J : Vertex X o n) (hJ : J.1 c = true)
    (y : CubeModule R res J.1) :
    DirectSum.lof R _ (fun J : Vertex X o n => CubeModule R res J.1) J y ∈
      L.summandOne p q c f o n :=
  Submodule.mem_sup_right ⟨_, facePart_lof_of_mem _ J hJ y⟩

/-- `x + β′(x) ∈ X₁` for `x ∈ CKh′(L(∗100))`. -/
theorem add_beta_mem_summandOne (J : Vertex X o n)
    (hJ : J.1 p = true ∧ J.1 q = false ∧ J.1 c = false) (x : CubeModule R res J.1) :
    DirectSum.lof R _ (fun J : Vertex X o n => CubeModule R res J.1) J x +
        L.beta p q c f o n (DirectSum.lof R _ (fun J : Vertex X o n => CubeModule R res J.1) J x)
      ∈ L.summandOne p q c f o n := by
  refine Submodule.mem_sup_left ⟨DirectSum.lof R _ _ J x, ?_⟩
  rw [LinearMap.comp_apply, facePart_lof_of_mem _ J hJ x]
  rfl

/-- Non-instance: `X₁` has no component at the vertices `∗000` (so `X₁ ≠ CKh′(L)`). -/
theorem facePart_eq_zero_of_mem_summandOne (hpq : p ≠ q) (z : ChainGroup R res o n)
    (hz : z ∈ L.summandOne p q c f o n) :
    facePart res (fun J => J p = false ∧ J q = false ∧ J c = false) o n z = 0 := by
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hz
  have h100 : facePart res (fun J => J p = false ∧ J q = false ∧ J c = false) o n
      (facePart res (fun J => J p = true ∧ J q = false ∧ J c = false) o n x) = 0 := by
    rw [← LinearMap.comp_apply, facePart_comp, facePart_eq_zero _
      fun J h => Bool.false_ne_true (h.1.1.symm.trans h.2.1), LinearMap.zero_apply]
  have h010 : ∀ w, facePart res (fun J => J p = false ∧ J q = false ∧ J c = false) o n
      (L.beta p q c f o n w) = 0 := by
    intro w
    rw [← facePart_comp_beta p q c L f hpq, ← LinearMap.comp_apply (facePart res _ o n),
      ← LinearMap.comp_assoc, facePart_comp, facePart_eq_zero _
        fun J h => Bool.false_ne_true (h.1.2.1.symm.trans h.2.2.1), LinearMap.zero_comp,
      LinearMap.zero_apply]
  have h1 : facePart res (fun J => J p = false ∧ J q = false ∧ J c = false) o n
      (facePart res (fun J => J c = true) o n y) = 0 := by
    rw [← LinearMap.comp_apply, facePart_comp, facePart_eq_zero _
      fun J h => Bool.false_ne_true (h.1.2.2.symm.trans h.2), LinearMap.zero_apply]
  rw [map_add, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add, h100,
    h010, h1, add_zero, add_zero]

variable {L} {L' : LeeCube C'} (T : ReidemeisterThree L L')

/-- The identification `L(∗ab1) ≅ L̃(∗ab1)` is forced on every component reaching off the move
disc: any bijection that is the identity on points there agrees with `compFace`. -/
theorem compFace_unique (J : X → Bool) (h : J T.c = true)
    (e : ConnectedComponents (res J) ≃ ConnectedComponents (res' J))
    (he : ∀ p (hp : p ∈ res J) (hp' : p ∈ res' J), p ∉ interior T.disc →
      e (.mk ⟨p, hp⟩) = .mk ⟨p, hp'⟩)
    (p : ℝ × ℝ) (hp : p ∈ res J) (hout : p ∉ interior T.disc) :
    e (.mk ⟨p, hp⟩) = T.compFace J h (.mk ⟨p, hp⟩) := by
  have hp' : p ∈ res' J := ((T.eq_off J ▸ (⟨hp, hout⟩ : p ∈ res J \ interior T.disc)) :
    p ∈ res' J \ interior T.disc).1
  rw [he p hp hp' hout, T.compFace_off J h p hp hp' hout]

/-- The birth `ι` of `L` is forced on every component reaching off the move disc: it sends the
arcs to themselves, so the component it misses is the small circle. -/
theorem birth_unique (J : X → Bool) (h : J T.a = true ∧ J T.b = true ∧ J T.c = false)
    (g : ConnectedComponents (res J) → ConnectedComponents (res (Function.update J T.a false)))
    (hg : ∀ p (hp : p ∈ res J) (hp' : p ∈ res (Function.update J T.a false)),
      p ∉ interior T.disc → g (.mk ⟨p, hp⟩) = .mk ⟨p, hp'⟩)
    (p : ℝ × ℝ) (hp : p ∈ res J) (hp' : p ∈ res (Function.update J T.a false))
    (hout : p ∉ interior T.disc) :
    g (.mk ⟨p, hp⟩) = T.birth J h (.mk ⟨p, hp⟩) := by
  rw [hg p hp hp' hout, T.birth_off J h p hp hp' hout]

/-- Off the move disc, changing one of the coordinates `a`, `b`, `c` does not change
`L̃(J)`. -/
theorem mem_res'_update_iff (x : X) (hx : x = T.a ∨ x = T.b ∨ x = T.c) (J : X → Bool)
    (v : Bool) (p : ℝ × ℝ) (hout : p ∉ interior T.disc) :
    p ∈ res' (Function.update J x v) ↔ p ∈ res' J := by
  have hK : p ∉ interior (T.smoothingDisc x) := fun h => hout (interior_mono (by
    rcases hx with rfl | rfl | rfl
    exacts [T.smoothingDisc_a_subset, T.smoothingDisc_b_subset, T.smoothingDisc_c_subset]) h)
  have key : ∀ J', p ∈ res' (Function.update J' x true) ↔ p ∈ res' J' := fun J' => by
    have := Set.ext_iff.1 (T.res'_eq_off J' x) p
    simp only [Set.mem_sdiff, hK, not_false_eq_true, and_true] at this
    exact this
  cases v
  · rw [← key (Function.update J x false), Function.update_idem, key]
  · exact key J

/-- The vertex `∗100` of `L` read in `L̃` (`J ↦ J ∘ swap a b`) has, off the move disc,
the same points as `L(J)`. -/
theorem mem_res'_swap_iff (J : X → Bool) (h : J T.a = true ∧ J T.b = false ∧ J T.c = false)
    (p : ℝ × ℝ) (hout : p ∉ interior T.disc) :
    p ∈ res' (J ∘ Equiv.swap T.a T.b) ↔ p ∈ res J := by
  have e : J ∘ Equiv.swap T.a T.b = Function.update (Function.update J T.a false) T.b true := by
    funext y
    by_cases hya : y = T.a
    · subst hya
      simp only [Function.comp_apply, Equiv.swap_apply_left, h.2.1, Function.update_apply,
        T.a_ne_b, ↓reduceIte]
    · by_cases hyb : y = T.b
      · subst hyb
        simp only [Function.comp_apply, Equiv.swap_apply_right, h.1, Function.update_apply,
          ↓reduceIte]
      · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hya hyb,
          Function.update_apply, hya, hyb, ↓reduceIte]
  rw [e, mem_res'_update_iff T T.b (Or.inr (Or.inl rfl)) _ _ p hout,
    mem_res'_update_iff T T.a (Or.inl rfl) _ _ p hout]
  exact ⟨fun hp => ((Set.ext_iff.1 (T.eq_off J) p).2 ⟨hp, hout⟩).1,
    fun hp => ((Set.ext_iff.1 (T.eq_off J) p).1 ⟨hp, hout⟩).1⟩

/-- The identification `L(∗100) ≅ L̃(∗010)` is determined on every component (field `comp_off`):
any bijection fixing the points off the move disc is `compOne`. -/
theorem compOne_unique (J : X → Bool) (h : J T.a = true ∧ J T.b = false ∧ J T.c = false)
    (e : ConnectedComponents (res J) ≃ ConnectedComponents (res' (J ∘ Equiv.swap T.a T.b)))
    (he : ∀ p (hp : p ∈ res J) (hp' : p ∈ res' (J ∘ Equiv.swap T.a T.b)),
      p ∉ interior T.disc → e (.mk ⟨p, hp⟩) = .mk ⟨p, hp'⟩) :
    e = T.compOne J h := by
  ext k
  obtain ⟨p, hp, hout, rfl⟩ := T.comp_off J (Or.inr h) k
  have hp' := (mem_res'_swap_iff T J h p hout).2 hp
  rw [he p hp hp' hout, T.compOne_off J h p hp hp' hout]

/-- The identification `L(∗ab1) ≅ L̃(∗ab1)` is determined on every component (field `comp_off`):
any bijection fixing the points off the move disc is `compFace`. -/
theorem compFace_unique_all (J : X → Bool) (h : J T.c = true)
    (e : ConnectedComponents (res J) ≃ ConnectedComponents (res' J))
    (he : ∀ p (hp : p ∈ res J) (hp' : p ∈ res' J),
      p ∉ interior T.disc → e (.mk ⟨p, hp⟩) = .mk ⟨p, hp'⟩) :
    e = T.compFace J h := by
  ext k
  obtain ⟨p, hp, hout, rfl⟩ := T.comp_off J (Or.inl h) k
  exact compFace_unique T J h e he p hp hout

/-- `ρ′₃(y) = y` on `CKh′(L(∗1))`, read in `CKh′(L̃(∗1))` along `compFace`. -/
theorem rho3_face (J : Vertex X o n) (hJ : J.1 T.c = true) (y : CubeModule R res J.1) :
    T.rho3 o n ⟨_, lof_mem_summandOne_of_face T.a T.b T.c L T.birth J hJ y⟩ =
      DirectSum.lof R _ (fun J : Vertex X o n => CubeModule R res' J.1) J
        (PiTensorProduct.reindex R (fun _ => DualNumber R) (T.compFace J.1 hJ) y) := by
  simp only [ReidemeisterThree.rho3, LinearMap.domRestrict_apply, LinearMap.comp_apply,
    LinearMap.add_apply, LinearMap.id_apply, ReidemeisterThree.transport,
    DirectSum.toModule_lof, dif_neg (fun h => Bool.false_ne_true (h.2.2.symm.trans hJ) :
      ¬(J.1 T.a = true ∧ J.1 T.b = false ∧ J.1 T.c = false)), dif_pos hJ]
  simp only [LeeCube.beta, LinearMap.comp_apply, facePart_lof, hJ, Bool.true_eq_false,
    and_false, ↓reduceIte, map_zero, add_zero, LinearEquiv.coe_coe]

omit [∀ J, Fintype (ConnectedComponents (res J))] in
/-- `J ↦ J ∘ swap a b` preserves the homological degree. -/
theorem card_comp_swap (a b : X) (J : Vertex X o n) :
    ((Finset.univ.filter fun y => (J.1 ∘ Equiv.swap a b) y = true).card : ℤ) - o = n := by
  rw [Finset.card_equiv (Equiv.swap a b) (t := Finset.univ.filter fun x => J.1 x = true)
    (by intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply])]
  exact J.2

/-- `transport` kills the face `∗010` of `L` (where the small circle lives). -/
theorem transport_comp_facePart :
    T.transport o n ∘ₗ facePart res (fun J => J T.a = false ∧ J T.b = true ∧ J T.c = false) o n =
      0 := by
  apply DirectSum.linearMap_ext R; intro J; apply LinearMap.ext; intro v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, facePart_lof, LinearMap.zero_comp,
    LinearMap.zero_apply]
  split_ifs with h
  · rw [ReidemeisterThree.transport, DirectSum.toModule_lof,
      dif_neg (fun h' => Bool.false_ne_true (h.1.symm.trans h'.1)),
      dif_neg (fun h' => Bool.false_ne_true (h.2.2.symm.trans h')), LinearMap.zero_apply]
  · exact map_zero _

/-- `ρ′₃(x + β′x) = x + β̃′x` for `x ∈ CKh′(L(∗100))`, read in `CKh′(L̃(∗010))` along
`compOne`. -/
theorem rho3_one (J : Vertex X o n) (hJ : J.1 T.a = true ∧ J.1 T.b = false ∧ J.1 T.c = false)
    (x : CubeModule R res J.1) :
    T.rho3 o n ⟨_, add_beta_mem_summandOne T.a T.b T.c L T.birth J hJ x⟩ =
      DirectSum.lof R _ (fun J : Vertex X o n => CubeModule R res' J.1)
          ⟨J.1 ∘ Equiv.swap T.a T.b, card_comp_swap T.a T.b J⟩
          (PiTensorProduct.reindex R (fun _ => DualNumber R) (T.compOne J.1 hJ) x) +
        L'.beta T.b T.a T.c T.birth' o n (DirectSum.lof R _
          (fun J : Vertex X o n => CubeModule R res' J.1)
          ⟨J.1 ∘ Equiv.swap T.a T.b, card_comp_swap T.a T.b J⟩
          (PiTensorProduct.reindex R (fun _ => DualNumber R) (T.compOne J.1 hJ) x)) := by
  have hβ : ∀ w, T.transport o n (L.beta T.a T.b T.c T.birth o n w) = 0 := by
    intro w
    rw [← facePart_comp_beta T.a T.b T.c L T.birth T.a_ne_b, ← LinearMap.comp_apply,
      ← LinearMap.comp_assoc, transport_comp_facePart, LinearMap.zero_comp, LinearMap.zero_apply]
  rw [ReidemeisterThree.rho3, LinearMap.domRestrict_apply, LinearMap.comp_apply, map_add, hβ,
    add_zero, ReidemeisterThree.transport, DirectSum.toModule_lof, dif_pos hJ,
    LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply]
  rfl

omit [DecidableEq X] [∀ J, Fintype (ConnectedComponents (res' J))] in
/-- `1 ∈ V` goes to `1 ∈ A′`. -/
theorem equiv_one : equiv R 1 = 1 :=
  QuadraticAlgebra.ext rfl rfl

omit [DecidableEq X] [∀ J, Fintype (ConnectedComponents (res' J))] in
/-- The Khovanov merge along `f` on a pure tensor. -/
theorem khovanov_mulAlong_tprod {ι κ : Type*} [Fintype ι] [DecidableEq κ] (f : ι → κ)
    (w : ι → DualNumber R) :
    Khovanov.mulAlong R f (PiTensorProduct.tprod R w) =
      PiTensorProduct.tprod R (fun k => ∏ i, (Pi.mulSingle (f i) (w i) : κ → DualNumber R) k) := by
  rw [Khovanov.mulAlong, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, ← Finset.prod_fn, PiTensorProduct.tprod_prod]
  rfl

omit [DecidableEq X] [∀ J, Fintype (ConnectedComponents (res' J))] in
/-- Lee's merge `m′` along `g` on a pure tensor. -/
theorem lee_mulAlong_tprod {ι κ : Type*} [Fintype κ] [DecidableEq ι] (g : κ → ι)
    (v : κ → DualNumber R) :
    Lee.mulAlong g (PiTensorProduct.tprod R v) =
      PiTensorProduct.tprod R (fun i => (equiv R).symm
        (∏ k, (Pi.mulSingle (g k) (equiv R (v k)) : ι → LeeAlgebra R) i)) := by
  rw [Lee.mulAlong, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm,
    PiTensorProduct.congr_tprod, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  change (PiTensorProduct.congr fun _ => equiv R).symm
    (∏ k, PiTensorProduct.tprod R (Pi.mulSingle (g k) (equiv R (v k)))) = _
  rw [← PiTensorProduct.tprod_prod, PiTensorProduct.congr_symm_tprod]
  simp only [Finset.prod_apply]

omit [DecidableEq X] [∀ J, Fintype (ConnectedComponents (res' J))] in
/-- A birth along `f` followed by `m′` along a left inverse `g` of `f` is the identity
(`m′(u ⊗ 1) = u`). -/
theorem lee_mulAlong_khovanov_mulAlong {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (f : ι → κ) (g : κ → ι) (hgf : Function.LeftInverse g f)
    (u : ⨂[R] _ : ι, DualNumber R) : Lee.mulAlong g (Khovanov.mulAlong R f u) = u := by
  suffices h : Lee.mulAlong g ∘ₗ Khovanov.mulAlong R f = LinearMap.id from
    LinearMap.congr_fun h u
  refine PiTensorProduct.ext (MultilinearMap.ext fun w => ?_)
  rw [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, khovanov_mulAlong_tprod,
    lee_mulAlong_tprod, LinearMap.compMultilinearMap_apply, LinearMap.id_apply]
  congr 1
  funext i
  have hv : ∀ k, (∏ i', (Pi.mulSingle (f i') (w i') : κ → DualNumber R) k) =
      if k = f (g k) then w (g k) else 1 := by
    intro k
    split_ifs with hk
    · rw [Finset.prod_eq_single (g k) (fun i' _ hi' => Pi.mulSingle_eq_of_ne
        (fun h => hi' (by rw [h, hgf i'])) _) (fun h => absurd (Finset.mem_univ _) h),
        ← hk, Pi.mulSingle_eq_same]
    · exact Finset.prod_eq_one fun i' _ => Pi.mulSingle_eq_of_ne
        (fun h => hk (by rw [h, hgf i'])) _
  rw [Finset.prod_eq_single (f i) (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ _) h),
    Pi.mulSingle_apply, if_pos (hgf i).symm, hv, if_pos (by rw [hgf i]), hgf i,
    LinearEquiv.symm_apply_apply]
  rw [Pi.mulSingle_apply]
  split_ifs with hi
  · rw [hv, if_neg (fun h => hk (by rw [h, ← hi])), equiv_one]
  · rfl

omit [DecidableEq X] [∀ J, Fintype (ConnectedComponents (res' J))] in
/-- The chain at the vertex `K = J` obtained from `u` through a birth and `m′` along a
left inverse is the chain `u` at `J`. -/
theorem lof_mulAlong_birth {m : ℤ} {K K' : X → Bool} (J : Vertex X o m) (e : J.1 = K)
    (hK : ((Finset.univ.filter fun y => K y = true).card : ℤ) - o = m)
    [DecidableEq (ConnectedComponents (res K'))] [DecidableEq (ConnectedComponents (res K))]
    (b : ConnectedComponents (res J.1) → ConnectedComponents (res K'))
    (g : ConnectedComponents (res K') → ConnectedComponents (res K))
    (hg : ∀ k, g (b k) = cast (congrArg (fun K => ConnectedComponents (res K)) e) k)
    (u : CubeModule R res J.1) :
    DirectSum.lof R _ (fun J : Vertex X o m => CubeModule R res J.1) ⟨K, hK⟩
        (Lee.mulAlong g (Khovanov.mulAlong R b u)) =
      DirectSum.lof R _ (fun J : Vertex X o m => CubeModule R res J.1) J u := by
  obtain ⟨J, hJ⟩ := J
  subst e
  rw [lee_mulAlong_khovanov_mulAlong b g (fun k => (hg k).trans (cast_eq _ k))]

omit [DecidableEq X] [∀ J, Fintype (ConnectedComponents (res J))] in
/-- The sign `(-1)^s : ℤ` of an edge acting on a map into the chain group. -/
theorem sign_smul_apply {m : ℤ} {M : Type u} [AddCommGroup M] [Module R M] (s : ℤˣ)
    (φ : M →ₗ[R] ChainGroup R res o m) (v : M) :
    ((s : ℤ) • φ) v = if s = 1 then φ v else -φ v := by
  rw [LinearMap.smul_apply]
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [if_pos rfl]
    exact one_smul ℤ (φ v)
  · rw [if_neg (by decide)]
    exact neg_one_smul ℤ (φ v)

/-- `ι` undoes the merge: on the face `∗110`, `facePart(∗110) ∘ d′ ∘ ι = -id`, the sign
`-(-1)^s` of `ι` cancelling the sign `(-1)^s` of the edge `∗010 → ∗110` (field `merge_birth`:
the merge is `m′` along a left inverse of the birth). This is what makes `X₁` `d′`-closed. -/
theorem facePart_differential_birthMap (J : Vertex X o (n + 1))
    (hJ : J.1 T.a = true ∧ J.1 T.b = true ∧ J.1 T.c = false) (u : CubeModule R res J.1) :
    facePart res (fun K => K T.a = true ∧ K T.b = true ∧ K T.c = false) o (n + 1)
        (differential R L.edge' C.sign o n (birthMap C T.a _ T.birth o n
          (DirectSum.lof R _ (fun J : Vertex X o (n + 1) => CubeModule R res J.1) J u))) =
      -DirectSum.lof R _ (fun J : Vertex X o (n + 1) => CubeModule R res J.1) J u := by
  have e : J.1 = Function.update (Function.update J.1 T.a false) T.a true := by
    rw [Function.update_idem, Function.update_eq_self_iff.2 hJ.1.symm]
  classical
  obtain ⟨g, hedge, hg⟩ := T.merge_birth J.1 hJ (Function.update_self _ _ _) e
  rw [birthMap, DirectSum.toModule_lof, dif_pos (⟨hJ, hJ.1⟩ : _ ∧ _), LinearMap.smul_apply,
    map_smul, map_smul, LinearMap.comp_apply, differential, DirectSum.toModule_lof,
    LinearMap.sum_apply, map_sum,
    Finset.sum_eq_single T.a (fun x _ hx => ?_) (fun h => absurd (Finset.mem_univ _) h)]
  · dsimp only
    rw [dif_pos (Function.update_self _ _ _), sign_smul_apply, LinearMap.comp_apply, hedge,
      lof_mulAlong_birth J e _ _ g hg u]
    rcases Int.units_eq_one_or (C.sign (Function.update J.1 T.a false) T.a) with hs | hs
    · rw [hs, if_pos rfl, facePart_lof, if_pos hJ, Units.val_one, Int.cast_one]
      exact neg_one_smul R
        (DirectSum.lof R _ (fun J : Vertex X o (n + 1) => CubeModule R res J.1) J u)
    · rw [hs, if_neg (by decide), map_neg, facePart_lof, if_pos hJ, Units.val_neg,
        Units.val_one, Int.cast_neg, Int.cast_one, neg_neg, one_smul]
  · dsimp only
    split_ifs with h
    · have hn : ¬(Function.update (Function.update J.1 T.a false) x true T.a = true ∧
          Function.update (Function.update J.1 T.a false) x true T.b = true ∧
          Function.update (Function.update J.1 T.a false) x true T.c = false) := fun h' =>
        Bool.false_ne_true
          (((Function.update_of_ne hx.symm _ _).trans (Function.update_self _ _ _)).symm.trans h'.1)
      rw [sign_smul_apply, LinearMap.comp_apply]
      split_ifs <;> simp only [map_neg, facePart_lof, hn, ↓reduceIte, neg_zero]
    · rw [LinearMap.zero_apply, map_zero]

/-- If `S` and `S'` agree off `int K`, a component `i` of `S` avoiding `int K` lies in one
component of `S'`, and any component of `S'` meeting `i` off `int K` is that one. -/
theorem componentsMeetOff_eq_mk {K S S' : Set (ℝ × ℝ)} (hS : S \ interior K = S' \ interior K)
    {i : ConnectedComponents S}
    (hi : ∀ q (hq : q ∈ S), ConnectedComponents.mk ⟨q, hq⟩ = i → q ∉ interior K)
    {j : ConnectedComponents S'} (hij : ComponentsMeetOff K i j) (p : ℝ × ℝ) (hp : p ∈ S)
    (hp' : p ∈ S') (hpi : ConnectedComponents.mk ⟨p, hp⟩ = i) :
    j = ConnectedComponents.mk ⟨p, hp'⟩ := by
  obtain ⟨q, hq, hq', -, hqi, rfl⟩ := hij
  have hsub : ∀ z ∈ connectedComponent (⟨p, hp⟩ : S), z.1 ∈ S' := fun z hz => by
    have hz' : ConnectedComponents.mk z = i :=
      (ConnectedComponents.coe_eq_coe'.2 hz).trans hpi
    have hzS : z.1 ∈ S \ interior K := ⟨z.2, hi z.1 z.2 hz'⟩
    rw [hS] at hzS
    exact hzS.1
  set B : Set S' := Subtype.val ⁻¹' (Subtype.val '' connectedComponent (⟨p, hp⟩ : S))
  have himg : Subtype.val '' B = Subtype.val '' connectedComponent (⟨p, hp⟩ : S) := by
    refine Set.image_preimage_eq_of_subset ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z.1, hsub z hz⟩, rfl⟩
  have hB : IsPreconnected B := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
    exact isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hpB : (⟨p, hp'⟩ : S') ∈ B := ⟨⟨p, hp⟩, mem_connectedComponent, rfl⟩
  have hqB : (⟨q, hq'⟩ : S') ∈ B :=
    ⟨⟨q, hq⟩, ConnectedComponents.coe_eq_coe'.1 (hqi.trans hpi.symm), rfl⟩
  exact ConnectedComponents.coe_eq_coe'.2 (hB.subset_connectedComponent hpB hqB)

/-- A saddle map along the components meeting off `int K`, between `S` and `S'` agreeing
off `int K`, is `m` along a map, or `Δ` along a map and a section, that sends every circle avoiding
`int K` to the circle through the same points. -/
theorem isSaddleMapAlong_fixes {K S S' : Set (ℝ × ℝ)} [Fintype (ConnectedComponents S)]
    [Fintype (ConnectedComponents S')] [DecidableEq (ConnectedComponents S')]
    (hS : S \ interior K = S' \ interior K)
    {g : (⨂[R] _ : ConnectedComponents S, DualNumber R) →ₗ[R]
      ⨂[R] _ : ConnectedComponents S', DualNumber R}
    (hg : IsSaddleMapAlong R (ComponentsMeetOff K) g) :
    (∃ f : ConnectedComponents S → ConnectedComponents S',
      (∀ i p (hp : p ∈ S) (hp' : p ∈ S'), ConnectedComponents.mk ⟨p, hp⟩ = i →
        (∀ q (hq : q ∈ S), ConnectedComponents.mk ⟨q, hq⟩ = i → q ∉ interior K) →
        f i = ConnectedComponents.mk ⟨p, hp'⟩) ∧ g = Khovanov.mulAlong R f) ∨
    ∃ (f : ConnectedComponents S' → ConnectedComponents S) (σ : _ → ConnectedComponents S'),
      (∀ k p (hp' : p ∈ S') (hp : p ∈ S), ConnectedComponents.mk ⟨p, hp'⟩ = k →
        (∀ q (hq : q ∈ S'), ConnectedComponents.mk ⟨q, hq⟩ = k → q ∉ interior K) →
        f k = ConnectedComponents.mk ⟨p, hp⟩) ∧ g = Khovanov.comulAlong R f σ := by
  rcases hg with ⟨f, hf, -, -, rfl⟩ | ⟨f, σ, hf, -, -, rfl⟩
  · exact .inl ⟨f, fun i p hp hp' hpi hi => componentsMeetOff_eq_mk hS hi (hf i) p hp hp' hpi,
      rfl⟩
  · refine .inr ⟨f, σ, fun k p hp' hp hpk hk => ?_, rfl⟩
    obtain ⟨q, hq, hq', hout, h1, h2⟩ := hf k
    exact componentsMeetOff_eq_mk hS.symm hk ⟨q, hq', hq, hout, h2, h1⟩ p hp' hp hpk

open Classical in
/-- The edges of `C̃` are tied to the move (fields `isSaddleMapAlong'`, `res'_eq_off`): the edge of
`C̃` at `x` out of `L̃(J)` is `m` along a map, or `Δ` along a map and a section, fixing every circle
that avoids the smoothing disc at `x` (it goes to the circle through the same points). So an edge
conjugated by a permutation of the circles of `L̃(J)` moving such a circle is not admitted. -/
theorem edge₂_fixes_of_avoid (J : X → Bool) (x : X) (h : J x = false) :
    (∃ f, (∀ i p (hp : p ∈ res' J) (hp' : p ∈ res' (Function.update J x true)),
        ConnectedComponents.mk ⟨p, hp⟩ = i →
        (∀ q (hq : q ∈ res' J), ConnectedComponents.mk ⟨q, hq⟩ = i →
          q ∉ interior (T.smoothingDisc x)) →
        f i = ConnectedComponents.mk ⟨p, hp'⟩) ∧ edge₂ J x h = Khovanov.mulAlong R f) ∨
    ∃ f σ, (∀ k p (hp' : p ∈ res' (Function.update J x true)) (hp : p ∈ res' J),
        ConnectedComponents.mk ⟨p, hp'⟩ = k →
        (∀ q (hq : q ∈ res' (Function.update J x true)), ConnectedComponents.mk ⟨q, hq⟩ = k →
          q ∉ interior (T.smoothingDisc x)) →
        f k = ConnectedComponents.mk ⟨p, hp⟩) ∧ edge₂ J x h = Khovanov.comulAlong R f σ :=
  isSaddleMapAlong_fixes (T.res'_eq_off J x).symm (T.isSaddleMapAlong' J x h)

open Classical in
/-- The edges of `C` are tied to the move (fields `isSaddleMapAlong`, `res_eq_off`): the edge of `C`
at `x` out of `L(J)` fixes every circle that avoids the smoothing disc at `x`. -/
theorem edge_fixes_of_avoid (J : X → Bool) (x : X) (h : J x = false) :
    (∃ f, (∀ i p (hp : p ∈ res J) (hp' : p ∈ res (Function.update J x true)),
        ConnectedComponents.mk ⟨p, hp⟩ = i →
        (∀ q (hq : q ∈ res J), ConnectedComponents.mk ⟨q, hq⟩ = i →
          q ∉ interior (T.smoothingDisc x)) →
        f i = ConnectedComponents.mk ⟨p, hp'⟩) ∧ edge J x h = Khovanov.mulAlong R f) ∨
    ∃ f σ, (∀ k p (hp' : p ∈ res (Function.update J x true)) (hp : p ∈ res J),
        ConnectedComponents.mk ⟨p, hp'⟩ = k →
        (∀ q (hq : q ∈ res (Function.update J x true)), ConnectedComponents.mk ⟨q, hq⟩ = k →
          q ∉ interior (T.smoothingDisc x)) →
        f k = ConnectedComponents.mk ⟨p, hp⟩) ∧ edge J x h = Khovanov.comulAlong R f σ :=
  isSaddleMapAlong_fixes (T.res_eq_off J x).symm (T.isSaddleMapAlong J x h)

/-- The relative sign of `C̃` (field `sign_hex`), which the `∗101` component of the chain-map
identity needs: for `J` at `∗000`, the four edges of `C̃` leaving `L̃(∗100)` and `L̃(∗010)` have
sign product `-1`. It does not follow from the `C` half with `sign_one`, `sign_face`, `d² = 0`
(over the zero ring `d² = 0` fixes no sign, and no other field fixes `C̃` at `∗100`). -/
theorem sign_hex' (J : X → Bool) (h : J T.a = false ∧ J T.b = false ∧ J T.c = false) :
    C'.sign (Function.update J T.a true) T.c * C'.sign (Function.update J T.a true) T.b *
      C'.sign (Function.update J T.b true) T.a * C'.sign (Function.update J T.b true) T.c = -1 :=
  (T.sign_hex J h).2

end Khovanov.Lee.Sanity

namespace Khovanov.Lee.Sanity.Degenerate

open Set Function

noncomputable section

/-- The box `[x₁, x₂] × [y₁, y₂]`. -/
def box (x₁ x₂ y₁ y₂ : ℝ) : Set (ℝ × ℝ) := Icc x₁ x₂ ×ˢ Icc y₁ y₂

theorem mem_box {x₁ x₂ y₁ y₂ : ℝ} {p : ℝ × ℝ} :
    p ∈ box x₁ x₂ y₁ y₂ ↔ (x₁ ≤ p.1 ∧ p.1 ≤ x₂) ∧ y₁ ≤ p.2 ∧ p.2 ≤ y₂ := by
  simp only [box, mem_prod, mem_Icc]

theorem isClosed_box (x₁ x₂ y₁ y₂ : ℝ) : IsClosed (box x₁ x₂ y₁ y₂) :=
  isClosed_Icc.prod isClosed_Icc

theorem isConnected_box {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    IsConnected (box x₁ x₂ y₁ y₂) :=
  (isConnected_Icc hx).prod (isConnected_Icc hy)

/-- The components of `S = ⋃ i, P i` for pairwise disjoint, closed, connected pieces `P i`. -/
theorem componentsEquiv {n : ℕ} (P : Fin n → Set (ℝ × ℝ)) (S : Set (ℝ × ℝ))
    (hS : ⋃ i, P i = S) (hc : ∀ i, IsClosed (P i)) (hconn : ∀ i, IsConnected (P i))
    (hd : Pairwise (Function.onFun Disjoint P)) :
    ∃ e : Fin n ≃ ConnectedComponents S,
      ∀ i (p : ℝ × ℝ) (_ : p ∈ P i) (hq : p ∈ S), e i = ConnectedComponents.mk ⟨p, hq⟩ := by
  classical
  subst hS
  set S := ⋃ i, P i
  have hex : ∀ q : S, ∃ i, q.1 ∈ P i := fun q => mem_iUnion.1 q.2
  let g : S → Fin n := fun q => Classical.choose (hex q)
  have hg : ∀ q : S, q.1 ∈ P (g q) := fun q => Classical.choose_spec (hex q)
  have hg_eq : ∀ (q : S) i, q.1 ∈ P i → g q = i := fun q i hi => by
    by_contra h
    exact Set.disjoint_left.1 (hd h) (hg q) hi
  have hgc : Continuous g := by
    refine continuous_discrete_rng.2 fun i => ?_
    have : (g ⁻¹' {i})ᶜ = Subtype.val ⁻¹' ⋃ j ∈ ({i}ᶜ : Set (Fin n)), P j := by
      ext q
      simp only [mem_compl_iff, mem_preimage, mem_singleton_iff, mem_iUnion, exists_prop]
      exact ⟨fun h => ⟨g q, h, hg q⟩, fun ⟨j, hj, hq⟩ h => hj (h ▸ (hg_eq q j hq).symm)⟩
    rw [← isClosed_compl_iff, this]
    exact (Set.toFinite _).isClosed_biUnion (fun j _ => hc j) |>.preimage continuous_subtype_val
  have hsub : ∀ i (q : S), q.1 ∈ P i → Subtype.val ⁻¹' P i ⊆ connectedComponent q := by
    intro i q hq
    refine IsPreconnected.subset_connectedComponent ?_ hq
    refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 (subset_iUnion P i)]
    exact (hconn i).isPreconnected
  have hcc : ∀ i (q q' : S), q.1 ∈ P i → q'.1 ∈ P i →
      ConnectedComponents.mk q = ConnectedComponents.mk q' := fun i q q' hq hq' =>
    ConnectedComponents.coe_eq_coe'.2 (hsub i q' hq' hq)
  let pt : ∀ i, S := fun i =>
    ⟨(hconn i).nonempty.some, mem_iUnion.2 ⟨i, (hconn i).nonempty.some_mem⟩⟩
  refine ⟨{ toFun := fun i => ConnectedComponents.mk (pt i)
            invFun := hgc.connectedComponentsLift
            left_inv := fun i => by
              simp only [Continuous.connectedComponentsLift_apply_coe]
              exact hg_eq _ i (hconn i).nonempty.some_mem
            right_inv := fun k => by
              obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe k
              simp only [Continuous.connectedComponentsLift_apply_coe]
              exact hcc (g q) _ q (hconn _).nonempty.some_mem (hg q) }, fun i p hp hq => ?_⟩
  exact hcc i _ ⟨p, hq⟩ (hconn i).nonempty.some_mem hp

/-- The move disc: the closed round disc of radius `4` about the origin. -/
def moveDisc : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 ≤ 16}

theorem mem_interior_moveDisc {q : ℝ × ℝ} (h : q.1 ^ 2 + q.2 ^ 2 < 16) :
    q ∈ interior moveDisc :=
  mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset
    ((isOpen_lt (f := fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) (g := fun _ => (16 : ℝ))
      (by fun_prop) continuous_const).mem_nhds h) fun x (hx : _ < _) =>
      show x.1 ^ 2 + x.2 ^ 2 ≤ 16 from hx.le)

theorem notMem_interior_moveDisc {q : ℝ × ℝ} (h : 16 < q.1 ^ 2 + q.2 ^ 2) :
    q ∉ interior moveDisc := fun hq =>
  have h' : q ∈ moveDisc := interior_subset hq
  absurd (show q.1 ^ 2 + q.2 ^ 2 ≤ 16 from h') (not_le.2 h)

theorem isClosedDisc_moveDisc : CurveDiagram.IsClosedDisc (ℝ × ℝ) moveDisc := by
  let E : ℂ ≃ₜ ℝ × ℝ := (Homeomorph.smulOfNeZero (4 : ℝ) (by norm_num)).trans
    Complex.equivRealProdCLM.toHomeomorph
  refine ⟨fun z => E z, E.isEmbedding.comp Topology.IsEmbedding.subtypeVal, ?_⟩
  have key : ∀ z : ℂ, (E z).1 ^ 2 + (E z).2 ^ 2 = 16 * ‖z‖ ^ 2 := fun z => by
    simp [E, Complex.sq_norm, Complex.normSq_apply]; ring
  ext p
  simp only [mem_range, Subtype.exists, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨z, hz, rfl⟩
    show (E z).1 ^ 2 + (E z).2 ^ 2 ≤ 16
    rw [key]; nlinarith [norm_nonneg z]
  · intro hp
    refine ⟨E.symm p, ?_, E.apply_symm_apply p⟩
    have := key (E.symm p); rw [E.apply_symm_apply] at this
    have hp' : p.1 ^ 2 + p.2 ^ 2 ≤ 16 := hp
    nlinarith [norm_nonneg (E.symm p)]

/-- The smoothing square `[-2, 2] × [-1, 1]`, common to the three crossings. -/
def sq : Set (ℝ × ℝ) := box (-2) 2 (-1) 1

theorem interior_sq : interior sq = Ioo (-2 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1 := by
  rw [sq, box, interior_prod_eq, interior_Icc, interior_Icc]

theorem sq_subset : sq ⊆ moveDisc := fun p hp => by
  rw [sq, mem_box] at hp
  show p.1 ^ 2 + p.2 ^ 2 ≤ 16
  nlinarith

theorem notMem_interior_sq {p : ℝ × ℝ} (h : p.1 ≤ -2 ∨ 2 ≤ p.1 ∨ 1 ≤ p.2) :
    p ∉ interior sq := by
  rw [interior_sq, mem_prod, mem_Ioo, mem_Ioo]
  rintro ⟨⟨h1, h2⟩, h3, h4⟩
  rcases h with h | h | h <;> linarith

theorem interior_sq_subset : interior sq ⊆ interior moveDisc := interior_mono sq_subset

/-- The left segment, leaving the move disc. -/
def o₁ : Set (ℝ × ℝ) := box (-10) (-1) 0 0
/-- The right segment, leaving the move disc. -/
def o₂ : Set (ℝ × ℝ) := box 1 10 0 0
/-- The small segment, inside the move disc. -/
def sm : Set (ℝ × ℝ) := box 0 0 0 3
/-- The bridge `o₁ — s`, inside the smoothing square. -/
def br₁ : Set (ℝ × ℝ) := box (-1) 0 0 0
/-- The bridge `s — o₂`, inside the smoothing square. -/
def br₂ : Set (ℝ × ℝ) := box 0 1 0 0

/-- Resolution `A`: three components. -/
def resA : Set (ℝ × ℝ) := o₁ ∪ o₂ ∪ sm
/-- Resolution `B`: two components. -/
def resB : Set (ℝ × ℝ) := resA ∪ br₁
/-- Resolution `C`: one component. -/
def resC : Set (ℝ × ℝ) := resB ∪ br₂

/-- The components of `A`. -/
def pA : Fin 3 → Set (ℝ × ℝ) := ![o₁, o₂, sm]
/-- The components of `B`. -/
def pB : Fin 2 → Set (ℝ × ℝ) := ![o₁ ∪ br₁ ∪ sm, o₂]
/-- The component of `C`. -/
def pC : Fin 1 → Set (ℝ × ℝ) := ![o₁ ∪ br₁ ∪ sm ∪ br₂ ∪ o₂]

theorem isConnected_big : IsConnected (o₁ ∪ br₁ ∪ sm) := by
  have h1 : IsConnected (o₁ ∪ br₁) :=
    IsConnected.union ⟨(-1, 0), by simp [o₁, mem_box], by simp [br₁, mem_box]⟩
      (isConnected_box (by norm_num) le_rfl) (isConnected_box (by norm_num) le_rfl)
  exact IsConnected.union ⟨(0, 0), Or.inr (by simp [br₁, mem_box]), by simp [sm, mem_box]⟩
    h1 (isConnected_box le_rfl (by norm_num))

theorem isConnected_all : IsConnected (o₁ ∪ br₁ ∪ sm ∪ br₂ ∪ o₂) := by
  have h1 : IsConnected (o₁ ∪ br₁ ∪ sm ∪ br₂) :=
    IsConnected.union ⟨(0, 0), Or.inr (by simp [sm, mem_box]), by simp [br₂, mem_box]⟩
      isConnected_big (isConnected_box (by norm_num) le_rfl)
  exact IsConnected.union ⟨(1, 0), Or.inr (by simp [br₂, mem_box]), by simp [o₂, mem_box]⟩
    h1 (isConnected_box (by norm_num) le_rfl)

theorem exA : ∃ e : Fin 3 ≃ ConnectedComponents resA,
    ∀ i (p : ℝ × ℝ) (_ : p ∈ pA i) (hq : p ∈ resA), e i = ConnectedComponents.mk ⟨p, hq⟩ := by
  refine componentsEquiv pA resA ?_ ?_ ?_ ?_
  · ext p; simp [pA, resA, Fin.exists_fin_succ, or_assoc]
  · intro i; fin_cases i <;> exact isClosed_box _ _ _ _
  · intro i; fin_cases i
    · exact isConnected_box (by norm_num) le_rfl
    · exact isConnected_box (by norm_num) le_rfl
    · exact isConnected_box le_rfl (by norm_num)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> rw [onFun, Set.disjoint_left] <;>
      rintro p hp hq <;> simp [pA, o₁, o₂, sm, mem_box] at hp hq <;> linarith

theorem big_le {p : ℝ × ℝ} (h : p ∈ o₁ ∪ br₁ ∪ sm) : p.1 ≤ 0 := by
  rcases h with (h | h) | h <;> simp only [o₁, br₁, sm, mem_box] at h <;> linarith

theorem exB : ∃ e : Fin 2 ≃ ConnectedComponents resB,
    ∀ i (p : ℝ × ℝ) (_ : p ∈ pB i) (hq : p ∈ resB), e i = ConnectedComponents.mk ⟨p, hq⟩ := by
  refine componentsEquiv pB resB ?_ ?_ ?_ ?_
  · ext p; simp only [pB, resB, resA, mem_iUnion, Fin.exists_fin_two]; simp; tauto
  · intro i; fin_cases i
    · exact ((isClosed_box _ _ _ _).union (isClosed_box _ _ _ _)).union (isClosed_box _ _ _ _)
    · exact isClosed_box _ _ _ _
  · intro i; fin_cases i
    · exact isConnected_big
    · exact isConnected_box (by norm_num) le_rfl
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> rw [onFun, Set.disjoint_left] <;>
      rintro p hp hq
    · exact absurd (big_le hp) (by simp [pB, o₂, mem_box] at hq; linarith)
    · exact absurd (big_le hq) (by simp [pB, o₂, mem_box] at hp; linarith)

theorem exC : ∃ e : Fin 1 ≃ ConnectedComponents resC,
    ∀ i (p : ℝ × ℝ) (_ : p ∈ pC i) (hq : p ∈ resC), e i = ConnectedComponents.mk ⟨p, hq⟩ := by
  refine componentsEquiv pC resC ?_ ?_ ?_ ?_
  · ext p; simp only [pC, resC, resB, resA, mem_iUnion]; simp; tauto
  · intro i; fin_cases i
    exact ((((isClosed_box _ _ _ _).union (isClosed_box _ _ _ _)).union
      (isClosed_box _ _ _ _)).union (isClosed_box _ _ _ _)).union (isClosed_box _ _ _ _)
  · intro i; fin_cases i; exact isConnected_all
  · intro i j hij; exact absurd (Subsingleton.elim i j) hij

/-- The components of `A`, listed as `o₁, o₂, s`. -/
def eA : Fin 3 ≃ ConnectedComponents resA := Classical.choose exA
/-- The components of `B`, listed as `o₁ ∪ s, o₂`. -/
def eB : Fin 2 ≃ ConnectedComponents resB := Classical.choose exB
/-- The component of `C`. -/
def eC : Fin 1 ≃ ConnectedComponents resC := Classical.choose exC

theorem eA_spec (i : Fin 3) (p : ℝ × ℝ) (hp : p ∈ pA i) (hq : p ∈ resA) :
    eA i = ConnectedComponents.mk ⟨p, hq⟩ := Classical.choose_spec exA i p hp hq
theorem eB_spec (i : Fin 2) (p : ℝ × ℝ) (hp : p ∈ pB i) (hq : p ∈ resB) :
    eB i = ConnectedComponents.mk ⟨p, hq⟩ := Classical.choose_spec exB i p hp hq
theorem eC_spec (i : Fin 1) (p : ℝ × ℝ) (hp : p ∈ pC i) (hq : p ∈ resC) :
    eC i = ConnectedComponents.mk ⟨p, hq⟩ := Classical.choose_spec exC i p hp hq

instance : Fintype (ConnectedComponents resA) := Fintype.ofEquiv _ eA
instance : Fintype (ConnectedComponents resB) := Fintype.ofEquiv _ eB
instance : Fintype (ConnectedComponents resC) := Fintype.ofEquiv _ eC

theorem pL_mem : ((-10 : ℝ), (0 : ℝ)) ∈ o₁ := by simp [o₁, mem_box]
theorem pR_mem : ((10 : ℝ), (0 : ℝ)) ∈ o₂ := by simp [o₂, mem_box]
theorem pS_mem : ((0 : ℝ), (3 : ℝ)) ∈ sm := by simp [sm, mem_box]

theorem sm_subset : sm ⊆ interior moveDisc := fun p hp => by
  simp only [sm, mem_box] at hp
  exact mem_interior_moveDisc (by nlinarith)

theorem br₁_subset : br₁ ⊆ interior sq := fun p hp => by
  simp only [br₁, mem_box] at hp
  rw [interior_sq]; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem br₂_subset : br₂ ⊆ interior sq := fun p hp => by
  simp only [br₂, mem_box] at hp
  rw [interior_sq]; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The merge `A → B`: `o₁, s ↦ o₁ ∪ s`, `o₂ ↦ o₂`. -/
def fAB : ConnectedComponents resA → ConnectedComponents resB :=
  fun k => eB (![0, 1, 0] (eA.symm k))

/-- The birth `B → A`: `o₁ ∪ s ↦ o₁`, `o₂ ↦ o₂`. -/
def bBA : ConnectedComponents resB → ConnectedComponents resA :=
  fun k => eA (Fin.castSucc (eB.symm k))

theorem meet_AB (k : ConnectedComponents resA) :
    ComponentsMeetOff sq k (fAB k) := by
  obtain ⟨i, rfl⟩ := eA.surjective k
  simp only [fAB, Equiv.symm_apply_apply]
  fin_cases i
  · refine ⟨((-10 : ℝ), (0 : ℝ)), by simp [resA, pL_mem], by simp [resB, resA, pL_mem],
      notMem_interior_sq (by norm_num), (eA_spec 0 _ pL_mem _).symm,
      (eB_spec 0 _ (by simp [pB, pL_mem]) _).symm⟩
  · refine ⟨((10 : ℝ), (0 : ℝ)), by simp [resA, pR_mem], by simp [resB, resA, pR_mem],
      notMem_interior_sq (by norm_num), (eA_spec 1 _ pR_mem _).symm,
      (eB_spec 1 _ (by simp [pB, pR_mem]) _).symm⟩
  · refine ⟨((0 : ℝ), (3 : ℝ)), by simp [resA, pS_mem], by simp [resB, resA, pS_mem],
      notMem_interior_sq (by norm_num), (eA_spec 2 _ pS_mem _).symm,
      (eB_spec 0 _ (by simp [pB, pS_mem]) _).symm⟩

theorem meet_BC (k : ConnectedComponents resB) :
    ComponentsMeetOff sq k (eC 0) := by
  obtain ⟨i, rfl⟩ := eB.surjective k
  fin_cases i
  · refine ⟨((-10 : ℝ), (0 : ℝ)), by simp [resB, resA, pL_mem], by simp [resC, resB, resA, pL_mem],
      notMem_interior_sq (by norm_num), (eB_spec 0 _ (by simp [pB, pL_mem]) _).symm,
      (eC_spec 0 _ (by simp [pC, pL_mem]) _).symm⟩
  · refine ⟨((10 : ℝ), (0 : ℝ)), by simp [resB, resA, pR_mem], by simp [resC, resB, resA, pR_mem],
      notMem_interior_sq (by norm_num), (eB_spec 1 _ pR_mem _).symm,
      (eC_spec 0 _ (by simp [pC, pR_mem]) _).symm⟩

theorem meet_symm {C C' : Set (ℝ × ℝ)} {k : ConnectedComponents C} {k' : ConnectedComponents C'}
    (h : ComponentsMeetOff sq k k') : ComponentsMeetOff sq k' k := by
  obtain ⟨p, hp, hp', h1, h2, h3⟩ := h
  exact ⟨p, hp', hp, h1, h3, h2⟩

theorem card_A : Fintype.card (ConnectedComponents resA) = 3 := by
  rw [← Fintype.card_congr eA, Fintype.card_fin]
theorem card_B : Fintype.card (ConnectedComponents resB) = 2 := by
  rw [← Fintype.card_congr eB, Fintype.card_fin]
theorem card_C : Fintype.card (ConnectedComponents resC) = 1 := by
  rw [← Fintype.card_congr eC, Fintype.card_fin]

/-- Over the zero ring any two linear maps agree. -/
theorem lin_eq {M N : Type} [AddCommMonoid M] [Module PUnit.{1} M] [AddCommMonoid N]
    [Module PUnit.{1} N] (f g : M →ₗ[PUnit.{1}] N) : f = g := by
  have := Module.subsingleton PUnit.{1} N
  exact LinearMap.ext fun _ => Subsingleton.elim _ _

/-- The resolution with configuration `i` (`0 = A`, `1 = B`, `2 = C`). -/
def res : Fin 3 → Set (ℝ × ℝ)
  | 0 => resA
  | 1 => resB
  | 2 => resC

instance instRes : ∀ i, Fintype (ConnectedComponents (res i))
  | 0 => inferInstanceAs (Fintype (ConnectedComponents resA))
  | 1 => inferInstanceAs (Fintype (ConnectedComponents resB))
  | 2 => inferInstanceAs (Fintype (ConnectedComponents resC))

theorem nonempty_res (i : Fin 3) : Nonempty (ConnectedComponents (res i)) := by
  fin_cases i
  exacts [⟨eA 0⟩, ⟨eB 0⟩, ⟨eC 0⟩]

/-- Configurations related by one saddle. -/
def Adj (i j : Fin 3) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)

instance (i j : Fin 3) : Decidable (Adj i j) := by unfold Adj; infer_instance

open Classical in
theorem saddle (i j : Fin 3) (h : Adj i j)
    (g : (⨂[PUnit.{1}] _ : ConnectedComponents (res i), DualNumber PUnit.{1}) →ₗ[PUnit.{1}]
      ⨂[PUnit.{1}] _ : ConnectedComponents (res j), DualNumber PUnit.{1}) :
    IsSaddleMapAlong PUnit.{1} (ComponentsMeetOff sq) g := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine .inl ⟨fAB, meet_AB, fun y => ?_, ?_, lin_eq _ _⟩
    · obtain ⟨i, rfl⟩ := eB.surjective y
      fin_cases i
      · exact ⟨eA 0, by simp [fAB]; rfl⟩
      · exact ⟨eA 1, by simp [fAB]; rfl⟩
    · show Fintype.card (ConnectedComponents resA) = Fintype.card (ConnectedComponents resB) + 1
      rw [card_A, card_B]
  · refine .inr ⟨fAB, bBA, fun k => meet_symm (meet_AB k), fun y => ?_, ?_, lin_eq _ _⟩
    · obtain ⟨i, rfl⟩ := eB.surjective y
      fin_cases i <;> simp [fAB, bBA] <;> rfl
    · show Fintype.card (ConnectedComponents resA) = Fintype.card (ConnectedComponents resB) + 1
      rw [card_A, card_B]
  · refine .inl ⟨fun _ => eC 0, meet_BC, fun y => ⟨eB 0, ?_⟩, ?_, lin_eq _ _⟩
    · obtain ⟨i, rfl⟩ := eC.surjective y
      rw [Subsingleton.elim i 0]
    · show Fintype.card (ConnectedComponents resB) = Fintype.card (ConnectedComponents resC) + 1
      rw [card_B, card_C]
  · refine .inr ⟨fun _ => eC 0, fun _ => eB 0, fun k => meet_symm (meet_BC k), fun y => ?_, ?_,
      lin_eq _ _⟩
    · obtain ⟨i, rfl⟩ := eC.surjective y
      show eC 0 = eC i
      rw [Subsingleton.elim i 0]
    · show Fintype.card (ConnectedComponents resB) = Fintype.card (ConnectedComponents resC) + 1
      rw [card_B, card_C]

theorem res_diff (i : Fin 3) {V : Set (ℝ × ℝ)} (hV : interior sq ⊆ V) :
    res i \ V = resA \ V := by
  have h1 : resB \ V = resA \ V := by
    rw [resB, union_sdiff_distrib, sdiff_eq_empty.2 (br₁_subset.trans hV), union_empty]
  fin_cases i
  · rfl
  · exact h1
  · show resC \ V = _
    rw [resC, union_sdiff_distrib, sdiff_eq_empty.2 (br₂_subset.trans hV), union_empty, h1]

theorem comp_off_res (i : Fin 3) (hi : i ≠ 0) (k : ConnectedComponents (res i)) :
    ∃ p, ∃ hp : p ∈ res i, p ∉ interior moveDisc ∧ ConnectedComponents.mk ⟨p, hp⟩ = k := by
  fin_cases i
  · exact absurd rfl hi
  · obtain ⟨j, rfl⟩ := eB.surjective k
    have hL : ((-10 : ℝ), (0 : ℝ)) ∈ resB := by simp [resB, resA, pL_mem]
    have hR : ((10 : ℝ), (0 : ℝ)) ∈ resB := by simp [resB, resA, pR_mem]
    fin_cases j
    · exact ⟨_, hL, notMem_interior_moveDisc (by norm_num),
        (eB_spec 0 _ (by simp [pB, pL_mem]) hL).symm⟩
    · exact ⟨_, hR, notMem_interior_moveDisc (by norm_num), (eB_spec 1 _ pR_mem hR).symm⟩
  · obtain ⟨j, rfl⟩ := eC.surjective k
    have hR : ((10 : ℝ), (0 : ℝ)) ∈ resC := by simp [resC, resB, resA, pR_mem]
    rw [Subsingleton.elim j 0]
    exact ⟨_, hR, notMem_interior_moveDisc (by norm_num),
      (eC_spec 0 _ (by simp [pC, pR_mem]) hR).symm⟩

theorem bBA_eB0 : bBA (eB 0) = eA 0 := by simp [bBA]
theorem bBA_eB1 : bBA (eB 1) = eA 1 := by simp [bBA]

theorem bBA_injective : Injective bBA := fun _ _ h =>
  eB.symm.injective (Fin.castSucc_injective _ (eA.injective h))

theorem bBA_off (p : ℝ × ℝ) (hp : p ∈ resB) (hp' : p ∈ resA) (hd : p ∉ interior moveDisc) :
    bBA (ConnectedComponents.mk ⟨p, hp⟩) = ConnectedComponents.mk ⟨p, hp'⟩ := by
  have h := hp'
  rcases h with (h | h) | h
  · rw [← eB_spec 0 p (by simp [pB, h]) hp, bBA_eB0, eA_spec 0 p h hp']
  · rw [← eB_spec 1 p h hp, bBA_eB1, eA_spec 1 p h hp']
  · exact absurd (sm_subset h) hd

theorem bBA_compl : ∃! k, k ∉ range bBA := by
  refine ⟨eA 2, ?_, fun k hk => ?_⟩
  · rintro ⟨y, hy⟩
    have := congrArg Fin.val (eA.injective hy)
    simp only [Fin.val_castSucc] at this
    have := (eB.symm y).isLt
    simp at *
    omega
  · obtain ⟨i, rfl⟩ := eA.surjective k
    fin_cases i
    · exact absurd ⟨eB 0, bBA_eB0⟩ hk
    · exact absurd ⟨eB 1, bBA_eB1⟩ hk
    · rfl

theorem bBA_inside (p : ℝ × ℝ) (hp : p ∈ resA)
    (hk : ConnectedComponents.mk ⟨p, hp⟩ ∉ range bBA) : p ∈ interior moveDisc := by
  have h := hp
  rcases h with (h | h) | h
  · exact absurd ⟨eB 0, by rw [bBA_eB0, eA_spec 0 p h hp]⟩ hk
  · exact absurd ⟨eB 1, by rw [bBA_eB1, eA_spec 1 p h hp]⟩ hk
  · exact sm_subset h

/-- The components of equal configurations. -/
def castCC {i j : Fin 3} (e : i = j) :
    ConnectedComponents (res i) ≃ ConnectedComponents (res j) :=
  Equiv.cast (congrArg (fun k => ConnectedComponents (res k)) e)

theorem castCC_mk {i j : Fin 3} (e : i = j) (p : ℝ × ℝ) (hp : p ∈ res i) (hp' : p ∈ res j) :
    castCC e (ConnectedComponents.mk ⟨p, hp⟩) = ConnectedComponents.mk ⟨p, hp'⟩ := by
  subst e; rfl

/-- The birth `B → A` at configurations equal to `B`, `A`. -/
def birthGen {i j : Fin 3} (hi : i = 1) (hj : j = 0) (k : ConnectedComponents (res i)) :
    ConnectedComponents (res j) :=
  castCC hj.symm (bBA (castCC hi k))

theorem birthGen_injective {i j : Fin 3} (hi : i = 1) (hj : j = 0) :
    Injective (birthGen hi hj) := by
  subst hi hj; exact bBA_injective

theorem birthGen_off {i j : Fin 3} (hi : i = 1) (hj : j = 0) (p : ℝ × ℝ) (hp : p ∈ res i)
    (hp' : p ∈ res j) (hd : p ∉ interior moveDisc) :
    birthGen hi hj (ConnectedComponents.mk ⟨p, hp⟩) = ConnectedComponents.mk ⟨p, hp'⟩ := by
  subst hi hj; exact bBA_off p hp hp' hd

theorem birthGen_compl {i j : Fin 3} (hi : i = 1) (hj : j = 0) :
    ∃! k, k ∉ range (birthGen hi hj) := by
  subst hi hj; exact bBA_compl

theorem birthGen_inside {i j : Fin 3} (hi : i = 1) (hj : j = 0) (p : ℝ × ℝ) (hp : p ∈ res j)
    (hk : ConnectedComponents.mk ⟨p, hp⟩ ∉ range (birthGen hi hj)) : p ∈ interior moveDisc := by
  subst hi hj; exact bBA_inside p hp hk

theorem merge_of {α β γ : Type} [Nonempty α] {b : α → β} (hb : Injective b) (c : α → γ) :
    ∃ g : β → γ, ∀ k, g (b k) = c k :=
  ⟨fun y => c (invFun b y), fun k => by simp only [leftInverse_invFun hb k]⟩

theorem isSaddleMap_of {ι κ : Type} [Fintype ι] [Fintype κ] {_ : DecidableEq κ}
    {r : ι → κ → Prop}
    {g : (⨂[PUnit.{1}] _ : ι, DualNumber PUnit.{1}) →ₗ[PUnit.{1}]
      ⨂[PUnit.{1}] _ : κ, DualNumber PUnit.{1}}
    (h : IsSaddleMapAlong PUnit.{1} r g) : IsSaddleMap PUnit.{1} g := by
  rcases h with ⟨f, -, hs, hc, rfl⟩ | ⟨f, σ, -, hl, hc, rfl⟩
  exacts [.inl ⟨f, hs, hc, rfl⟩, .inr ⟨f, σ, hl, hc, rfl⟩]

theorem pair_of {ι κ : Type} [Fintype ι] [Fintype κ] {_ : DecidableEq κ} {r : ι → κ → Prop}
    {g g' : (⨂[PUnit.{1}] _ : ι, DualNumber PUnit.{1}) →ₗ[PUnit.{1}]
      ⨂[PUnit.{1}] _ : κ, DualNumber PUnit.{1}}
    (h : IsSaddleMapAlong PUnit.{1} r g) :
    (∃ f, g = Khovanov.mulAlong PUnit.{1} f ∧ g' = Khovanov.Lee.mulAlong f) ∨
      ∃ f σ, g = Khovanov.comulAlong PUnit.{1} f σ ∧ g' = Khovanov.Lee.comulAlong f σ := by
  rcases h with ⟨f, -, -, -, -⟩ | ⟨f, σ, -, -, -, -⟩
  exacts [.inl ⟨f, lin_eq _ _, lin_eq _ _⟩, .inr ⟨f, σ, lin_eq _ _, lin_eq _ _⟩]

/-- The configuration of the vertex `J` of `L`: `A` at `∗010`, `C` at `∗100, ∗001, ∗111`. -/
def cfg (J : Fin 3 → Bool) : Fin 3 :=
  match J 0, J 1, J 2 with
  | false, true, false => 0
  | true, false, false => 2
  | false, false, true => 2
  | true, true, true => 2
  | _, _, _ => 1

theorem forall_J {P : (Fin 3 → Bool) → Prop} (h : ∀ u v w : Bool, P ![u, v, w])
    (J : Fin 3 → Bool) : P J := by
  have e : J = ![J 0, J 1, J 2] := by ext i; fin_cases i <;> rfl
  rw [e]; exact h _ _ _

theorem adj_L : ∀ (J : Fin 3 → Bool) (x : Fin 3), J x = false →
    Adj (cfg J) (cfg (update J x true)) :=
  forall_J (by decide)

theorem adj_L' : ∀ (J : Fin 3 → Bool) (x : Fin 3), J x = false →
    Adj (cfg (J ∘ Equiv.swap 0 1)) (cfg (update J x true ∘ Equiv.swap 0 1)) :=
  forall_J (by decide)

theorem cfg_swap_swap : ∀ J : Fin 3 → Bool, cfg J = cfg ((J ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1) :=
  forall_J (by decide)

theorem cfg_face : ∀ J : Fin 3 → Bool, J 2 = true → cfg J = cfg (J ∘ Equiv.swap 0 1) :=
  forall_J (by decide)

theorem cfg_ne_zero : ∀ J : Fin 3 → Bool,
    (J 2 = true ∨ (J 0 = true ∧ J 1 = false ∧ J 2 = false)) → cfg J ≠ 0 :=
  forall_J (by decide)

theorem cfg_110 : ∀ J : Fin 3 → Bool, (J 0 = true ∧ J 1 = true ∧ J 2 = false) → cfg J = 1 :=
  forall_J (by decide)

theorem cfg_010 : ∀ J : Fin 3 → Bool, (J 0 = true ∧ J 1 = true ∧ J 2 = false) →
    cfg (update J 0 false) = 0 :=
  forall_J (by decide)

theorem cfg'_110 : ∀ J : Fin 3 → Bool, (J 1 = true ∧ J 0 = true ∧ J 2 = false) →
    cfg (J ∘ Equiv.swap 0 1) = 1 :=
  forall_J (by decide)

theorem cfg'_100 : ∀ J : Fin 3 → Bool, (J 1 = true ∧ J 0 = true ∧ J 2 = false) →
    cfg (update J 1 false ∘ Equiv.swap 0 1) = 0 :=
  forall_J (by decide)

/-- The resolutions of `L`. -/
def resL (J : Fin 3 → Bool) : Set (ℝ × ℝ) := res (cfg J)

/-- The resolutions of `L̃`: those of `L` read along `swap a b`. -/
def resL' (J : Fin 3 → Bool) : Set (ℝ × ℝ) := res (cfg (J ∘ Equiv.swap 0 1))

instance (J : Fin 3 → Bool) : Fintype (ConnectedComponents (resL J)) := instRes (cfg J)
instance (J : Fin 3 → Bool) : Fintype (ConnectedComponents (resL' J)) := instRes _

/-- The edges of `L`: `0`, the only map over the zero ring. -/
def edgeL (J : Fin 3 → Bool) (x : Fin 3) (_ : J x = false) :
    CubeModule PUnit.{1} resL J →ₗ[PUnit.{1}] CubeModule PUnit.{1} resL (update J x true) := 0

/-- The edges of `L̃`. -/
def edgeL' (J : Fin 3 → Bool) (x : Fin 3) (_ : J x = false) :
    CubeModule PUnit.{1} resL' J →ₗ[PUnit.{1}] CubeModule PUnit.{1} resL' (update J x true) := 0

open Classical in
theorem saddle_L (J : Fin 3 → Bool) (x : Fin 3) (h : J x = false) :
    IsSaddleMapAlong PUnit.{1} (ComponentsMeetOff sq) (edgeL J x h) :=
  saddle _ _ (adj_L J x h) _

open Classical in
theorem saddle_L' (J : Fin 3 → Bool) (x : Fin 3) (h : J x = false) :
    IsSaddleMapAlong PUnit.{1} (ComponentsMeetOff sq) (edgeL' J x h) :=
  saddle _ _ (adj_L' J x h) _

/-- The Khovanov cube of `L` over the zero ring; every sign is `1` except the edge
`∗100 → ∗101`, so that the relative sign `sign_hex` is `-1`. -/
def cubeL : CubeComplex PUnit.{1} resL edgeL where
  isSaddleMap J x h := isSaddleMap_of (saddle_L J x h)
  sign J x := if J = ![true, false, false] ∧ x = 2 then -1 else 1
  d_comp_d _ _ := lin_eq _ _

/-- The Khovanov cube of `L̃` over the zero ring; every sign is `1` except the edge
`∗010 → ∗011` (the edge `∗100 → ∗101` of `L` read along `swap a b`). -/
def cubeL' : CubeComplex PUnit.{1} resL' edgeL' where
  isSaddleMap J x h := isSaddleMap_of (saddle_L' J x h)
  sign J x := if J = ![false, true, false] ∧ x = 2 then -1 else 1
  d_comp_d _ _ := lin_eq _ _

/-- Lee's cube of `L` over the zero ring. -/
def leeL : LeeCube cubeL where
  edge' _ _ _ := 0
  isSaddlePair J x h := pair_of (saddle_L J x h)
  d_comp_d _ _ := lin_eq _ _

/-- Lee's cube of `L̃` over the zero ring. -/
def leeL' : LeeCube cubeL' where
  edge' _ _ _ := 0
  isSaddlePair J x h := pair_of (saddle_L' J x h)
  d_comp_d _ _ := lin_eq _ _

/-- A DEGENERATE Reidemeister III datum: over the zero ring `PUnit`, on the cartoon cubes
`leeL`, `leeL'` (one smoothing square for the three crossings, `L̃(J) = L(J ∘ swap a b)`).
It shows the fields are jointly satisfiable; it is not Figure 7's move. -/
def reidemeisterThree : ReidemeisterThree leeL leeL' where
  a := 0
  b := 1
  c := 2
  a_ne_b := by decide
  a_ne_c := by decide
  b_ne_c := by decide
  disc := moveDisc
  isClosedDisc := isClosedDisc_moveDisc
  eq_off J := (res_diff _ interior_sq_subset).trans (res_diff _ interior_sq_subset).symm
  smoothingDisc _ := sq
  smoothingDisc_a_subset := sq_subset
  smoothingDisc_b_subset := sq_subset
  smoothingDisc_c_subset := sq_subset
  res_eq_off _ _ := (res_diff _ subset_rfl).trans (res_diff _ subset_rfl).symm
  res'_eq_off _ _ := (res_diff _ subset_rfl).trans (res_diff _ subset_rfl).symm
  isSaddleMapAlong J x h := saddle_L J x h
  isSaddleMapAlong' J x h := saddle_L' J x h
  compOne J _ := castCC (cfg_swap_swap J)
  compOne_off _ _ p hp hp' _ := castCC_mk _ p hp hp'
  compFace J h := castCC (cfg_face J h)
  compFace_off _ _ p hp hp' _ := castCC_mk _ p hp hp'
  comp_off J h k := comp_off_res _ (cfg_ne_zero J h) k
  birth J h := birthGen (cfg_110 J h) (cfg_010 J h)
  birth_off _ _ p hp hp' hd := birthGen_off _ _ p hp hp' hd
  birth' J h := birthGen (cfg'_110 J h) (cfg'_100 J h)
  birth'_off _ _ p hp hp' hd := birthGen_off _ _ p hp hp' hd
  sign_one := forall_J (by decide)
  sign_face := forall_J (by decide)
  sign_hex := forall_J (by decide)
  edge_one _ _ _ _ _ _ _ := lin_eq _ _
  edge_face _ _ _ _ _ := lin_eq _ _
  merge_birth J h _ e := by
    have := nonempty_res (cfg J)
    obtain ⟨g, hg⟩ := merge_of (birthGen_injective (cfg_110 J h) (cfg_010 J h))
      (cast (congrArg (fun K => ConnectedComponents (resL K)) e))
    exact ⟨g, lin_eq _ _, hg⟩
  merge_birth' J h _ e := by
    have := nonempty_res (cfg (J ∘ Equiv.swap 0 1))
    obtain ⟨g, hg⟩ := merge_of (birthGen_injective (cfg'_110 J h) (cfg'_100 J h))
      (cast (congrArg (fun K => ConnectedComponents (resL' K)) e))
    exact ⟨g, lin_eq _ _, hg⟩
  birth_injective J h := birthGen_injective _ _
  birth'_injective J h := birthGen_injective _ _
  birth_compl J h := birthGen_compl _ _
  birth_compl_inside J h p hp hk := birthGen_inside _ _ p hp hk
  birth'_compl J h := birthGen_compl _ _
  birth'_compl_inside J h p hp hk := birthGen_inside _ _ p hp hk

end

end Khovanov.Lee.Sanity.Degenerate
