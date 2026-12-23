import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.FlipRelations

/-!
# Coordinate changes along diagonal exchanges: bijectivity, renaming and relations

The relations between exchanges, for any maps obeying the rule of the diagonal exchange. The faces
of the later gluings are found from those of the first one, so only the position of the exchanged
edges in the first gluing is a hypothesis. Edges of different gluings are compared by renaming,
which gives isomorphisms of the skew fields.

## Main definitions

* `Canon.TriangleGluing.relabelEquiv`: the isomorphism of skew fields that renames the edges.

## Main results

* `Canon.TriangleGluing.IsDiagonalExchangeMap.bijective`,
  `Canon.TriangleGluing.IsDiagonalExchangeMap.comp_relabelEquiv`
* `Canon.TriangleGluing.IsDiagonalExchangeMap.involution`,
  `Canon.TriangleGluing.IsDiagonalExchangeMap.square`,
  `Canon.TriangleGluing.IsDiagonalExchangeMap.pentagon`
-/

namespace Canon

open BasedQuantumTorus

section Rotation

variable {α : Type*} {s t u : Fin 3 → α}

/-- Being the same cyclically ordered triple is transitive. -/
theorem IsRotation.trans (h : IsRotation s t) (h' : IsRotation t u) : IsRotation s u := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨d', hd'⟩ := h'
  exact ⟨d + d', fun n => by rw [hd, hd', add_assoc]⟩

/-- A triple may be rotated by one place. -/
theorem IsRotation.rotate {x y z : α} (h : IsRotation s ![x, y, z]) :
    IsRotation s ![y, z, x] :=
  h.trans ⟨2, fun n => by fin_cases n <;> rfl⟩

/-- Two equal cyclic triples whose last entries agree, and differ from the others, are equal. -/
theorem IsRotation.eq_of_last {x y z x' y' : α} (h : IsRotation s ![x, y, z])
    (h' : IsRotation s ![x', y', z]) (hx : x ≠ z) (hy : y ≠ z) : x' = x ∧ y' = y := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨d', hd'⟩ := h'
  have e : ∀ n, ![x, y, z] n = ![x', y', z] (n + (d' - d)) := fun n => by
    have := (hd (n - d)).symm.trans (hd' (n - d))
    rwa [sub_add_cancel, show n - d + d' = n + (d' - d) by abel] at this
  have e₀ := e 0
  have e₁ := e 1
  generalize d' - d = c at e₀ e₁
  fin_cases c
  · exact ⟨e₀.symm, e₁.symm⟩
  · exact absurd e₁ hy
  · exact absurd e₀ hx

end Rotation

namespace TriangleGluing

variable {E E' F F' F₁ F₂ F₃ F₄ F₅ : Type*}

/-- An exchange moves the faces of a given labelling of the square as displayed and carries every
other face along. -/
theorem IsFlip.exists_faces {G : TriangleGluing E F} {G' : TriangleGluing E F'} {i j k l m : E}
    {T₁ T₂ : F} (hf : G.IsFlip G' i) (hne : T₁ ≠ T₂) (h₁ : IsRotation (G.side T₁) ![l, k, i])
    (h₂ : IsRotation (G.side T₂) ![j, m, i]) :
    ∃ π : F ≃ F', IsRotation (G'.side (π T₁)) ![m, l, i] ∧
      IsRotation (G'.side (π T₂)) ![k, j, i] ∧
      ∀ f, f ≠ T₁ → f ≠ T₂ → IsRotation (G'.side (π f)) (G.side f) := by
  obtain ⟨j', k', l', m', S₁, S₂, π, hne', r₁, r₂, r₁', r₂', hr⟩ := hf
  obtain ⟨hj, hk, hl, hm⟩ := side_ne_of_square ⟨T₁, T₂, hne, h₁, h₂⟩
  have key : ∀ {S : F} {x y : E}, IsRotation (G.side S) ![x, y, i] → S = T₁ ∨ S = T₂ := by
    intro S x y hS
    obtain ⟨d₁, g₁⟩ := h₁
    obtain ⟨d₂, g₂⟩ := h₂
    obtain ⟨d, g⟩ := hS
    rcases incidence_of_square hne g₁ g₂ (f := S) (n := 2 - d) (by simp [g]) with e | e
    exacts [Or.inl (congrArg Prod.fst e), Or.inr (congrArg Prod.fst e)]
  rcases key r₁ with rfl | rfl <;> rcases key r₂ with rfl | rfl
  · exact absurd rfl hne'
  · obtain ⟨rfl, rfl⟩ := h₁.eq_of_last r₁ hl hk
    obtain ⟨rfl, rfl⟩ := h₂.eq_of_last r₂ hj hm
    exact ⟨π, r₁', r₂', hr⟩
  · obtain ⟨rfl, rfl⟩ := h₁.eq_of_last r₂ hl hk
    obtain ⟨rfl, rfl⟩ := h₂.eq_of_last r₁ hj hm
    exact ⟨π, r₂', r₁', fun f a b => hr f b a⟩
  · exact absurd rfl hne'

/-- Three different faces, the first two forming the square of the exchanged edge, become three
different faces with the displayed sides. -/
theorem IsFlip.exists_three_faces {G : TriangleGluing E F} {G' : TriangleGluing E F'}
    {i j k l m x y z : E} {T₁ T₂ T₃ : F} (hf : G.IsFlip G' i) (h₁₂ : T₁ ≠ T₂) (h₁₃ : T₁ ≠ T₃)
    (h₂₃ : T₂ ≠ T₃) (h₁ : IsRotation (G.side T₁) ![l, k, i])
    (h₂ : IsRotation (G.side T₂) ![j, m, i]) (h₃ : IsRotation (G.side T₃) ![x, y, z]) :
    ∃ U₁ U₂ U₃ : F', U₁ ≠ U₂ ∧ U₁ ≠ U₃ ∧ U₂ ≠ U₃ ∧ IsRotation (G'.side U₁) ![m, l, i] ∧
      IsRotation (G'.side U₂) ![k, j, i] ∧ IsRotation (G'.side U₃) ![x, y, z] := by
  obtain ⟨π, r₁, r₂, hr⟩ := hf.exists_faces h₁₂ h₁ h₂
  exact ⟨π T₁, π T₂, π T₃, π.injective.ne h₁₂, π.injective.ne h₁₃, π.injective.ne h₂₃, r₁, r₂,
    (hr T₃ h₁₃.symm h₂₃.symm).trans h₃⟩

/-- A diagonal exchange is undone by the exchange of the new diagonal. -/
theorem IsFlip.symm {G : TriangleGluing E F} {G' : TriangleGluing E F'} {i : E}
    (hf : G.IsFlip G' i) : G'.IsFlip G i := by
  classical
  obtain ⟨j, k, l, m, T₁, T₂, π, hne, r₁, r₂, r₁', r₂', hr⟩ := hf
  refine ⟨k, l, m, j, π T₁, π T₂, π.symm.trans (Equiv.swap T₁ T₂), π.injective.ne hne, r₁', r₂',
    ?_, ?_, fun f h₁ h₂ => ?_⟩
  · simpa using r₂
  · simpa using r₁
  · obtain ⟨g, rfl⟩ := π.surjective f
    have g₁ : g ≠ T₁ := fun h => h₁ (congrArg π h)
    have g₂ : g ≠ T₂ := fun h => h₂ (congrArg π h)
    obtain ⟨d, hd⟩ := hr g g₁ g₂
    refine ⟨-d, fun n => ?_⟩
    simp [Equiv.swap_apply_of_ne_of_ne g₁ g₂, hd]

variable [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ}

omit [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] in
/-- Renaming the edges permutes the skew adjacency matrix. -/
theorem skewAdjacency_relabel (G : TriangleGluing E F) (e : E ≃ E') (a b : E') :
    (G.relabel e).skewAdjacency a b = G.skewAdjacency (e.symm a) (e.symm b) := by
  simp [skewAdjacency, cornerCount, relabel, Equiv.eq_symm_apply]

/-- The renaming of exponents. -/
def relabelExponent (e : E ≃ E') : (E → ℤ) →+ (E' → ℤ) where
  toFun a := a ∘ e.symm
  map_zero' := rfl
  map_add' _ _ := rfl

omit [DecidableEq E] [DecidableEq E'] in
/-- The renaming of exponents matches the forms of a gluing and of its renaming. -/
theorem dotProduct_mulVec_relabelExponent (G : TriangleGluing E F) (e : E ≃ E') (a b : E → ℤ) :
    relabelExponent e a ⬝ᵥ (G.relabel e).skewAdjacency.mulVec (relabelExponent e b) =
      a ⬝ᵥ G.skewAdjacency.mulVec b := by
  simp only [dotProduct, Matrix.mulVec, skewAdjacency_relabel, relabelExponent]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← e.sum_comp]
  simp

/-- The renaming of the edges of a gluing as an isomorphism of the skew fields. -/
noncomputable def relabelEquiv (G : TriangleGluing E F) (q : Rˣ) (e : E ≃ E') :
    FractionRing q G.skewAdjacency ≃ₐ[R] FractionRing q (G.relabel e).skewAdjacency :=
  AlgEquiv.ofAlgHom
    (mapFraction (relabelExponent e)
      (fun a b => congrArg (q ^ ·) (G.dotProduct_mulVec_relabelExponent e a b))
      fun a b h => funext fun x => by simpa [relabelExponent] using congrFun h (e x))
    (mapFraction (relabelExponent e.symm)
      (fun a b => congrArg (q ^ ·) (by
        have := G.dotProduct_mulVec_relabelExponent e (relabelExponent e.symm a)
          (relabelExponent e.symm b)
        simpa [relabelExponent, Function.comp_def] using this.symm))
      fun a b h => funext fun x => by simpa [relabelExponent] using congrFun h (e.symm x))
    (fractionAlgHom_ext fun a => by simp [relabelExponent, Function.comp_def])
    (fractionAlgHom_ext fun a => by simp [relabelExponent, Function.comp_def])

/-- The value of the renaming at a generator. -/
@[simp]
theorem relabelEquiv_fractionGen (G : TriangleGluing E F) (e : E ≃ E') (a : E) :
    G.relabelEquiv q e (G.fractionGen q a) = (G.relabel e).fractionGen q (e a) := by
  have : (Pi.single a (1 : ℤ) : E → ℤ) ∘ e.symm = Pi.single (e a) 1 := by
    funext x
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  simp [relabelEquiv, fractionGen, gen, relabelExponent, this]

variable {G : TriangleGluing E F} [Fintype F]

omit [Fintype E] [Fintype E'] [DecidableEq E'] in
/-- The skew adjacency matrix after an exchange, in any labelling of the square. -/
theorem exchangedForm_of_isFlip [Fintype F'] {G' : TriangleGluing E' F'} {e : E' ≃ E}
    {i j k l m : E} (hf : G.IsFlip (G'.relabel e) i) (hsq : G.IsSquare i j k l m) (h g : E) :
    G'.skewAdjacency (e.symm h) (e.symm g) = G.skewAdjacency h g +
      exchangeShift i k m h * G.skewAdjacency i g -
        exchangeShift i k m g * G.skewAdjacency i h := by
  obtain ⟨T₁, T₂, hne, r₁, r₂⟩ := hsq
  obtain ⟨π, r₁', r₂', hr⟩ := hf.exists_faces hne r₁ r₂
  rw [← skewAdjacency_relabel]
  exact skewAdjacency_of_exchange _ π hne r₁ r₂ r₁' r₂' hr h g

namespace IsDiagonalExchangeMap

variable [Fintype F'] {G' : TriangleGluing E' F'} {e : E' ≃ E} {i : E}
variable {Φ : FractionRing q G'.skewAdjacency →ₐ[R] FractionRing q G.skewAdjacency}

/-- A map obeying the rule is the exchange map of any labelling of its square. -/
theorem eq_exchangeHom (hΦ : IsDiagonalExchangeMap G G' q e i Φ) {j k l m : E}
    (hsq : G.IsSquare i j k l m) :
    Φ = G.exchangeHom q G' e (side_ne_of_square hsq).2.1 (side_ne_of_square hsq).2.2.2
      (exchangedForm_of_isFlip hΦ.1 hsq) :=
  hΦ.eq q (G.isDiagonalExchangeMap_exchangeHom q G' e hsq hΦ.1 _ _ _)

/-- A map obeying the rule of a diagonal exchange is bijective. -/
theorem bijective (hΦ : IsDiagonalExchangeMap G G' q e i Φ) : Function.Bijective Φ := by
  obtain ⟨j, k, l, m, T₁, T₂, -, hne, r₁, r₂, -⟩ := hΦ.1
  have hsq : G.IsSquare i j k l m := ⟨T₁, T₂, hne, r₁, r₂⟩
  obtain ⟨-, hk, -, hm⟩ := side_ne_of_square hsq
  have hci : exchangeShift i k m i = -2 := by simp [exchangeShift, hk, hm]
  refine ⟨RingHom.injective Φ.toRingHom, ?_⟩
  rw [hΦ.eq_exchangeHom hsq, exchangeHom, AlgHom.coe_comp]
  have hθ : Function.Surjective
      (mutationAlgHom (u := q) G.skewAdjacency_transpose (Pi.single i 1)
        (Pi.single_ne_zero_iff.2 one_ne_zero)) := by
    intro z
    obtain ⟨r, s, -, rfl⟩ := exists_inv_mul_eq q _ z
    set v : E → ℤ := Pi.single i 1
    have hv : v ≠ 0 := Pi.single_ne_zero_iff.2 one_ne_zero
    have hmon : ∀ x, ∃ y, mutationAlgHom (u := q) G.skewAdjacency_transpose v hv y =
        toFractionRing q G.skewAdjacency x := by
      intro x
      induction x using BasedQuantumTorus.induction_on with
      | algebraMap c => exact ⟨algebraMap R _ c, by simp⟩
      | monomial a =>
        obtain ⟨b, hb⟩ := (transvection_bijective G.skewAdjacency_transpose v).2 a
        refine ⟨mutationAlgHom G.skewAdjacency_transpose (-v) (neg_ne_zero.2 hv)
          (toFractionRing q _ (monomial q _ b)), ?_⟩
        rw [← AlgHom.comp_apply, mutationAlgHom_comp_neg, mapFraction_monomial, hb]
      | mul x y hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        exact ⟨a * b, by simp [ha, hb]⟩
      | add x y hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        exact ⟨a + b, by simp [ha, hb]⟩
    obtain ⟨a, ha⟩ := hmon r
    obtain ⟨b, hb⟩ := hmon s
    exact ⟨b⁻¹ * a, by rw [map_mul, map_inv₀, ha, hb]⟩
  refine hθ.comp fun z => ?_
  obtain ⟨r, s, -, rfl⟩ := exists_inv_mul_eq q _ z
  have hmon : ∀ x, ∃ y, mapFraction (exchangeExponent e i k m)
      (fun a b => congrArg (q ^ ·)
        (dotProduct_mulVec_exchangeExponent e i k m (exchangedForm_of_isFlip hΦ.1 hsq) a b))
      (exchangeExponent_injective e hk hm) y = toFractionRing q G.skewAdjacency x := by
    intro x
    induction x using BasedQuantumTorus.induction_on with
    | algebraMap c => exact ⟨algebraMap R _ c, by simp⟩
    | monomial a =>
      refine ⟨toFractionRing q _ (monomial q _
        ((a + Pi.single i (exchangeShift i k m ⬝ᵥ a)) ∘ e)), ?_⟩
      rw [mapFraction_monomial]
      congr 2
      simp only [exchangeExponent, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.comp_assoc,
        Equiv.self_comp_symm, Function.comp_id, dotProduct_add, dotProduct_single, hci, add_assoc,
        ← Pi.single_add]
      rw [show exchangeShift i k m ⬝ᵥ a + (exchangeShift i k m ⬝ᵥ a +
        -2 * (exchangeShift i k m ⬝ᵥ a)) = 0 by ring, Pi.single_zero, add_zero]
    | mul x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a * b, by simp [ha, hb]⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by simp [ha, hb]⟩
  obtain ⟨a, ha⟩ := hmon r
  obtain ⟨b, hb⟩ := hmon s
  exact ⟨b⁻¹ * a, by rw [map_mul, map_inv₀, ha, hb]⟩

omit [Fintype F] [Fintype F'] in
/-- The rule is the same with the edges of the exchanged gluing renamed as those of the first. -/
theorem comp_relabelEquiv (hΦ : IsDiagonalExchangeMap G G' q e i Φ) :
    IsDiagonalExchangeMap G (G'.relabel e) q (Equiv.refl E) i
      (Φ.comp (G'.relabelEquiv q e).symm.toAlgHom) := by
  refine ⟨hΦ.1, fun j k l m hsq => ?_⟩
  have hval : ∀ a, (Φ.comp (G'.relabelEquiv q e).symm.toAlgHom)
      ((G'.relabel e).fractionGen q ((Equiv.refl E).symm a)) =
      Φ (G'.fractionGen q (e.symm a)) := fun a => by
    rw [AlgHom.comp_apply]
    congr 1
    simp [AlgEquiv.symm_apply_eq]
  simpa only [hval] using hΦ.2 j k l m hsq

omit [Fintype F] [Fintype F'] in
/-- The rule is natural in a renaming of the edges of the first gluing. -/
theorem relabelEquiv_comp {E₀ : Type*} [Fintype E₀] [DecidableEq E₀] (e₀ : E ≃ E₀)
    (hΦ : IsDiagonalExchangeMap G G' q e i Φ) :
    IsDiagonalExchangeMap (G.relabel e₀) G' q (e.trans e₀) (e₀ i)
      ((G.relabelEquiv q e₀).toAlgHom.comp Φ) := by
  have hsymm : ∀ {f : F} {x y z : E₀}, IsRotation ((G.relabel e₀).side f) ![x, y, z] →
      IsRotation (G.side f) ![e₀.symm x, e₀.symm y, e₀.symm z] := by
    rintro f x y z ⟨d, hd⟩
    refine ⟨d, fun n => e₀.injective ?_⟩
    rw [show e₀ (G.side f n) = (G.relabel e₀).side f n from rfl, hd]
    generalize n + d = p
    fin_cases p <;> simp
  refine ⟨?_, ?_⟩
  · obtain ⟨j, k, l, m, T₁, T₂, π, hne, r₁, r₂, r₁', r₂', hr⟩ := hΦ.1
    have map : ∀ {g : Fin 3 → E} {x y z : E}, IsRotation g ![x, y, z] →
        IsRotation (fun n => e₀ (g n)) ![e₀ x, e₀ y, e₀ z] := by
      rintro g x y z ⟨d, hd⟩
      refine ⟨d, fun n => ?_⟩
      simp only [hd]
      generalize n + d = p
      fin_cases p <;> rfl
    refine ⟨e₀ j, e₀ k, e₀ l, e₀ m, T₁, T₂, π, hne, map r₁, map r₂, map r₁', map r₂',
      fun f h₁ h₂ => ?_⟩
    obtain ⟨d, hd⟩ := hr f h₁ h₂
    exact ⟨d, fun n => congrArg e₀ (hd n)⟩
  intro j k l m hsq
  obtain ⟨j, rfl⟩ := e₀.surjective j
  obtain ⟨k, rfl⟩ := e₀.surjective k
  obtain ⟨l, rfl⟩ := e₀.surjective l
  obtain ⟨m, rfl⟩ := e₀.surjective m
  obtain ⟨T₁, T₂, hne, r₁, r₂⟩ := hsq
  have hsq' : G.IsSquare i j k l m := ⟨T₁, T₂, hne, by simpa using hsymm r₁,
    by simpa using hsymm r₂⟩
  obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := hΦ.2 j k l m hsq'
  let ψ := (G.relabelEquiv q e₀).toAlgHom
  have hy : ∀ a, ((G.relabelEquiv q e₀).toAlgHom.comp Φ)
      (G'.fractionGen q ((e.trans e₀).symm (e₀ a))) = ψ (Φ (G'.fractionGen q (e.symm a))) :=
    fun a => by simp [ψ]
  have hx : ∀ a, (G.relabel e₀).fractionGen q (e₀ a) = ψ (G.fractionGen q a) := fun a => by
    simp [ψ]
  simp only [hy, hx, Ne, e₀.apply_eq_iff_eq]
  simp only at a₀ a₁
  refine ⟨?_, fun h b₁ b₂ b₃ b₄ b₅ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a₀, map_inv₀]
  · obtain ⟨h, rfl⟩ := e₀.surjective h
    simp only [e₀.apply_eq_iff_eq] at b₁ b₂ b₃ b₄ b₅
    rw [hy, hx, a₁ h b₁ b₂ b₃ b₄ b₅]
  all_goals intros
  · obtain ⟨u₁, u₂, u₃, u₄⟩ := a₂ ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
    simp [u₁, u₂, u₃, u₄]
  · obtain ⟨u₁, u₂, u₃⟩ := a₃ ‹_› ‹_›
    simp [u₁, u₂, u₃]
  · obtain ⟨u₁, u₂, u₃⟩ := a₄ ‹_› ‹_›
    simp [u₁, u₂, u₃]
  · obtain ⟨u₁, u₂⟩ := a₅ ‹_› ‹_›
    simp [u₁, u₂]
  · obtain ⟨u₁, u₂⟩ := a₆ ‹_› ‹_›
    simp [u₁, u₂]
  · obtain ⟨u₁, u₂, u₃⟩ := a₇ ‹_› ‹_›
    simp [u₁, u₂, u₃]
  · obtain ⟨u₁, u₂, u₃⟩ := a₈ ‹_› ‹_›
    simp [u₁, u₂, u₃]
  · obtain ⟨u₁, u₂⟩ := a₉ ‹_› ‹_›
    simp [u₁, u₂]

end IsDiagonalExchangeMap

variable {G₁ : TriangleGluing E F₁} {G₂ : TriangleGluing E F₂} {G₃ : TriangleGluing E F₃}
variable {G₄ : TriangleGluing E F₄} {G₅ : TriangleGluing E F₅}
variable [Fintype F₁] [Fintype F₂] [Fintype F₃] [Fintype F₄] [Fintype F₅]

omit [Fintype E] [DecidableEq E] [Fintype F] [Fintype F₁] [Fintype F₂] [Fintype F₃] [Fintype F₄]
  [Fintype F₅] in
/-- The squares at two edges on no common face, before and after the exchange at the other one:
neither edge is a side of the square at the other. -/
theorem exists_square_squares {a b : E}
    (hdisj : ∀ f, ¬((∃ n, G.side f n = a) ∧ ∃ n, G.side f n = b))
    (f₁ : G.IsFlip (G₁.relabel (Equiv.refl E)) a) (f₃ : G.IsFlip (G₃.relabel (Equiv.refl E)) b) :
    ∃ j k l m j' k' l' m', G.IsSquare a j k l m ∧ G.IsSquare b j' k' l' m' ∧
      G₁.IsSquare b j' k' l' m' ∧ G₃.IsSquare a j k l m ∧ a ≠ b ∧
      (j ≠ b ∧ k ≠ b ∧ l ≠ b ∧ m ≠ b) ∧ (j' ≠ a ∧ k' ≠ a ∧ l' ≠ a ∧ m' ≠ a) := by
  obtain ⟨j, k, l, m, A₁, A₂, -, hA, a₁, a₂, -⟩ := id f₁
  obtain ⟨j', k', l', m', B₁, B₂, -, hB, b₁, b₂, -⟩ := id f₃
  have mem : ∀ {f : F} {x y z : E}, IsRotation (G.side f) ![x, y, z] →
      (∃ n, G.side f n = x) ∧ (∃ n, G.side f n = y) ∧ ∃ n, G.side f n = z := by
    rintro f x y z ⟨d, hd⟩
    exact ⟨⟨0 - d, by simp [hd]⟩, ⟨1 - d, by simp [hd]⟩, ⟨2 - d, by simp [hd]⟩⟩
  have hBA : ∀ {f : F} {x y : E} {g : F} {x' y' : E}, IsRotation (G.side f) ![x, y, a] →
      IsRotation (G.side g) ![x', y', b] → f ≠ g := fun hf hg e =>
    hdisj _ ⟨(mem hf).2.2, e ▸ (mem hg).2.2⟩
  obtain ⟨π, -, -, hr⟩ := f₁.exists_faces hA a₁ a₂
  obtain ⟨ρ, -, -, hr'⟩ := f₃.exists_faces hB b₁ b₂
  refine ⟨j, k, l, m, j', k', l', m', ⟨A₁, A₂, hA, a₁, a₂⟩, ⟨B₁, B₂, hB, b₁, b₂⟩,
    ⟨π B₁, π B₂, π.injective.ne hB, (hr B₁ (hBA a₁ b₁).symm (hBA a₂ b₁).symm).trans b₁,
      (hr B₂ (hBA a₁ b₂).symm (hBA a₂ b₂).symm).trans b₂⟩,
    ⟨ρ A₁, ρ A₂, ρ.injective.ne hA, (hr' A₁ (hBA a₁ b₁) (hBA a₁ b₂)).trans a₁,
      (hr' A₂ (hBA a₂ b₁) (hBA a₂ b₂)).trans a₂⟩,
    fun e => hdisj A₁ ⟨(mem a₁).2.2, e ▸ (mem a₁).2.2⟩,
    ⟨fun e => hdisj A₂ ⟨(mem a₂).2.2, e ▸ (mem a₂).1⟩,
      fun e => hdisj A₁ ⟨(mem a₁).2.2, e ▸ (mem a₁).2.1⟩,
      fun e => hdisj A₁ ⟨(mem a₁).2.2, e ▸ (mem a₁).1⟩,
      fun e => hdisj A₂ ⟨(mem a₂).2.2, e ▸ (mem a₂).2.1⟩⟩,
    ⟨fun e => hdisj B₂ ⟨e ▸ (mem b₂).1, (mem b₂).2.2⟩,
      fun e => hdisj B₁ ⟨e ▸ (mem b₁).2.1, (mem b₁).2.2⟩,
      fun e => hdisj B₁ ⟨e ▸ (mem b₁).1, (mem b₁).2.2⟩,
      fun e => hdisj B₂ ⟨e ▸ (mem b₂).2.1, (mem b₂).2.2⟩⟩⟩

omit [Fintype E] [DecidableEq E] [Fintype F] [Fintype F₁] [Fintype F₂] [Fintype F₃] [Fintype F₄]
  [Fintype F₅] in
/-- The squares of a pentagon: if `a` and `b` lie on one common face, in which they are met
anticlockwise as `a, x, b`, and on two other different faces, then the first five squares met by
exchanges at `a, b, a, b` have as sides `a, b` and five edges `s` different from both. -/
theorem exists_pentagon_squares {a b x : E} {A B C : F} (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (hA : ∃ n, G.side A n = a) (hB : IsRotation (G.side B) ![a, x, b])
    (hC : ∃ n, G.side C n = b) (f₁ : G.IsFlip (G₁.relabel (Equiv.refl E)) a)
    (f₂ : G₁.IsFlip (G₂.relabel (Equiv.refl E)) b) (f₃ : G₂.IsFlip (G₃.relabel (Equiv.refl E)) a)
    (f₄ : G₃.IsFlip (G₄.relabel (Equiv.refl E)) b) :
    ∃ s : Fin 5 → E, (∀ t, s t ≠ a) ∧ (∀ t, s t ≠ b) ∧
      G.IsSquare a (s 2) (s 1) (s 0) b ∧ G.IsSquare b a (s 4) (s 3) (s 2) ∧
      G₁.IsSquare b (s 0) (s 4) (s 3) a ∧ G₂.IsSquare a (s 3) (s 2) (s 1) b ∧
      G₃.IsSquare b (s 1) (s 0) (s 4) a ∧ G₄.IsSquare a (s 4) (s 3) (s 2) b := by
  have rot : ∀ {f : F} {c : E}, (∃ n, G.side f n = c) →
      ∃ u v, IsRotation (G.side f) ![u, v, c] := by
    rintro f c ⟨n, rfl⟩
    refine ⟨G.side f (n + 1), G.side f (n + 2), 2 - n, fun p => ?_⟩
    obtain ⟨p, rfl⟩ : ∃ p', p = p' + n := ⟨p - n, (sub_add_cancel p n).symm⟩
    rw [show p + n + (2 - n) = p + 2 by abel]
    fin_cases p <;> simp [add_comm]
  obtain ⟨s₀, s₁, rA⟩ := rot hA
  obtain ⟨s₃, s₄, rC'⟩ := rot hC
  have rC : IsRotation (G.side C) ![b, s₃, s₄] := rC'.rotate.rotate
  -- the squares of the five exchanges
  have qa : G.IsSquare a x s₁ s₀ b := ⟨A, B, hab, rA, hB.rotate⟩
  have qb : G.IsSquare b a s₄ s₃ x := ⟨C, B, hbc.symm, rC', hB⟩
  obtain ⟨A₁, B₁, C₁, ab₁, ac₁, bc₁, rA₁, rB₁, rC₁⟩ :=
    f₁.exists_three_faces hab hac hbc rA hB.rotate rC
  have q₁ : G₁.IsSquare b s₀ s₄ s₃ a := ⟨C₁, A₁, ac₁.symm, rC₁.rotate, rA₁.rotate⟩
  obtain ⟨C₂, A₂, B₂, ca₂, cb₂, ab₂, rC₂, rA₂, rB₂⟩ :=
    f₂.exists_three_faces ac₁.symm bc₁.symm ab₁ rC₁.rotate rA₁.rotate rB₁
  have q₂ : G₂.IsSquare a s₃ x s₁ b := ⟨B₂, C₂, cb₂.symm, rB₂, rC₂.rotate⟩
  obtain ⟨B₃, C₃, A₃, bc₃, ba₃, ca₃, rB₃, rC₃, rA₃⟩ :=
    f₃.exists_three_faces cb₂.symm ab₂.symm ca₂ rB₂ rC₂.rotate rA₂
  have q₃ : G₃.IsSquare b s₁ s₀ s₄ a := ⟨A₃, B₃, ba₃.symm, rA₃, rB₃.rotate⟩
  obtain ⟨A₄, B₄, C₄, ab₄, ac₄, bc₄, rA₄, rB₄, rC₄⟩ :=
    f₄.exists_three_faces ba₃.symm ca₃.symm bc₃ rA₃ rB₃.rotate rC₃
  have q₄ : G₄.IsSquare a s₄ s₃ x b := ⟨C₄, A₄, ac₄.symm, rC₄, rA₄.rotate⟩
  -- none of the five sides is a diagonal
  obtain ⟨u₂, u₁, u₀, -⟩ := side_ne_of_square qa
  obtain ⟨-, w₄, w₃, w₂⟩ := side_ne_of_square qb
  obtain ⟨v₀, -, -, -⟩ := side_ne_of_square q₁
  obtain ⟨u₃, -, -, -⟩ := side_ne_of_square q₂
  obtain ⟨v₁, -, -, -⟩ := side_ne_of_square q₃
  obtain ⟨u₄, -, -, -⟩ := side_ne_of_square q₄
  exact ⟨![s₀, s₁, x, s₃, s₄], fun t => by fin_cases t <;> assumption,
    fun t => by fin_cases t <;> assumption, qa, qb, q₁, q₂, q₃, q₄⟩

namespace IsDiagonalExchangeMap

omit [Fintype F₃] [Fintype F₄] [Fintype F₅] in
/-- An exchange followed by the exchange back sends each generator to that of the same edge. -/
theorem involution {i : E}
    {Φ : FractionRing q G₁.skewAdjacency →ₐ[R] FractionRing q G.skewAdjacency}
    {Ψ : FractionRing q G₂.skewAdjacency →ₐ[R] FractionRing q G₁.skewAdjacency}
    (hΦ : IsDiagonalExchangeMap G G₁ q (Equiv.refl E) i Φ)
    (hΨ : IsDiagonalExchangeMap G₁ G₂ q (Equiv.refl E) i Ψ) (h : E) :
    Φ (Ψ (G₂.fractionGen q h)) = G.fractionGen q h := by
  obtain ⟨j, k, l, m, T₁, T₂, -, hne, r₁, r₂, -⟩ := hΦ.1
  obtain ⟨π, r₁', r₂', -⟩ := hΦ.1.exists_faces hne r₁ r₂
  have hsq : G.IsSquare i j k l m := ⟨T₁, T₂, hne, r₁, r₂⟩
  have hsq' : G₁.IsSquare i k l m j := ⟨π T₁, π T₂, π.injective.ne hne, r₁', r₂'⟩
  obtain ⟨hj, hk, hl, hm⟩ := side_ne_of_square hsq
  have hform : G₁.ExchangedForm G₂ i j l := fun a b => by
    have := exchangedForm_of_isFlip hΨ.1 hsq' a b
    simpa [exchangeShift, add_comm] using this
  have hΨ' : Ψ = G₁.exchangeHom q G₂ (Equiv.refl E) hj hl hform := by
    rw [hΨ.eq_exchangeHom hsq']
    refine fractionAlgHom_ext_gen fun a => ?_
    obtain ⟨a, rfl⟩ := (Equiv.refl E).symm.surjective a
    change exchangeHom _ _ _ _ _ _ _ (fractionGen _ _ _) =
      exchangeHom _ _ _ _ _ _ _ (fractionGen _ _ _)
    rw [exchangeHom_fractionGen, exchangeHom_fractionGen]
    simp [exchangeShift, add_comm]
  rw [hΦ.eq_exchangeHom hsq, hΨ']
  exact exchangeHom_involution q hsq hk hm hj hl _ hform h

omit [Fintype F₅] in
/-- Exchanges at two edges on no common face commute. -/
theorem square {a b : E}
    (hdisj : ∀ f, ¬((∃ n, G.side f n = a) ∧ ∃ n, G.side f n = b))
    {Φ₁ : FractionRing q G₁.skewAdjacency →ₐ[R] FractionRing q G.skewAdjacency}
    {Φ₂ : FractionRing q G₂.skewAdjacency →ₐ[R] FractionRing q G₁.skewAdjacency}
    {Ψ₁ : FractionRing q G₃.skewAdjacency →ₐ[R] FractionRing q G.skewAdjacency}
    {Ψ₂ : FractionRing q G₄.skewAdjacency →ₐ[R] FractionRing q G₃.skewAdjacency}
    (h₁ : IsDiagonalExchangeMap G G₁ q (Equiv.refl E) a Φ₁)
    (h₂ : IsDiagonalExchangeMap G₁ G₂ q (Equiv.refl E) b Φ₂)
    (h₃ : IsDiagonalExchangeMap G G₃ q (Equiv.refl E) b Ψ₁)
    (h₄ : IsDiagonalExchangeMap G₃ G₄ q (Equiv.refl E) a Ψ₂) (h : E) :
    Φ₁ (Φ₂ (G₂.fractionGen q h)) = Ψ₁ (Ψ₂ (G₄.fractionGen q h)) := by
  obtain ⟨j, k, l, m, j', k', l', m', sqa, sqb, sqb', sqa', hab, ⟨jb, kb, lb, mb⟩, -, ka, -, ma⟩ :=
    exists_square_squares hdisj h₁.1 h₃.1
  have hσ : G.skewAdjacency a b = 0 := by
    simp [skewAdjacency_row_of_square sqa, jb, kb, lb, mb]
  rw [h₁.eq_exchangeHom sqa, h₂.eq_exchangeHom sqb', h₃.eq_exchangeHom sqb,
    h₄.eq_exchangeHom sqa']
  exact exchangeHom_comm q hσ hab _ _ _ _ kb mb ka ma _ _ _ _ h

/-- The pentagon: if `a` and `b` lie on one common face, in which they are met anticlockwise as
`a, x, b`, and on two other different faces, then the five exchanges at `a, b, a, b, a` send each
generator to that of its edge with `a` and `b` exchanged. -/
theorem pentagon {a b x : E} {A B C : F} (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (hA : ∃ n, G.side A n = a) (hB : IsRotation (G.side B) ![a, x, b])
    (hC : ∃ n, G.side C n = b) (hne : a ≠ b)
    {Φ₁ : FractionRing q G₁.skewAdjacency →ₐ[R] FractionRing q G.skewAdjacency}
    {Φ₂ : FractionRing q G₂.skewAdjacency →ₐ[R] FractionRing q G₁.skewAdjacency}
    {Φ₃ : FractionRing q G₃.skewAdjacency →ₐ[R] FractionRing q G₂.skewAdjacency}
    {Φ₄ : FractionRing q G₄.skewAdjacency →ₐ[R] FractionRing q G₃.skewAdjacency}
    {Φ₅ : FractionRing q G₅.skewAdjacency →ₐ[R] FractionRing q G₄.skewAdjacency}
    (h₁ : IsDiagonalExchangeMap G G₁ q (Equiv.refl E) a Φ₁)
    (h₂ : IsDiagonalExchangeMap G₁ G₂ q (Equiv.refl E) b Φ₂)
    (h₃ : IsDiagonalExchangeMap G₂ G₃ q (Equiv.refl E) a Φ₃)
    (h₄ : IsDiagonalExchangeMap G₃ G₄ q (Equiv.refl E) b Φ₄)
    (h₅ : IsDiagonalExchangeMap G₄ G₅ q (Equiv.refl E) a Φ₅) (h : E) :
    Φ₁ (Φ₂ (Φ₃ (Φ₄ (Φ₅ (G₅.fractionGen q h))))) = G.fractionGen q (Equiv.swap a b h) := by
  obtain ⟨s, hsa, hsb, qa, qb, q₁, q₂, q₃, q₄⟩ :=
    exists_pentagon_squares hab hac hbc hA hB hC h₁.1 h₂.1 h₃.1 h₄.1
  rw [h₁.eq_exchangeHom qa, h₂.eq_exchangeHom q₁, h₃.eq_exchangeHom q₂, h₄.eq_exchangeHom q₃,
    h₅.eq_exchangeHom q₄]
  exact exchangeHom_pentagon q hne hsa hsb (skewAdjacency_row_of_square qa)
    (skewAdjacency_row_of_square qb) _ _ _ _ _ h

end IsDiagonalExchangeMap

end TriangleGluing

end Canon
