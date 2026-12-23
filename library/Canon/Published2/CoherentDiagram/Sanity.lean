import Canon.Published2.CoherentDiagram
import Canon.Published2.CoherentDiagram.SimplicialFunctor

/-!
# Tests for homotopy coherent diagrams

* The space of morphisms from `i` to `j > i` in `|ℭ[Δᴶ]|` is a cube with one coordinate for every
  element strictly between `i` and `j`; there are no morphisms from `j` to `i`; composition
  concatenates.
* In a topological monoid the diagrams of shape `{0 < 1 < 2}` are two elements and a path that ends
  at their product; it need not be constant.  The restriction to `{0 < 2}` is the start of the path.
* The restriction along a monotone map is the composition with Mathlib's functor of simplicial
  thickenings.
-/

namespace Published2.CoherentDiagramTests

open CategoryTheory TopologicalThickening

universe v u

variable {J K : Type v} [LinearOrder J] [LinearOrder K]

attribute [local instance] topologicalThickening

/-- There are no morphisms against the order. -/
theorem isEmpty_hom {i j : J} (h : i < j) : IsEmpty (j ⟶[TopCat.{v}] i) :=
  ⟨fun p => h.not_ge (Cube.le p)⟩

/-- Composition is concatenation. -/
theorem eComp_apply {i j k : J} (p : i ⟶[TopCat.{v}] j) (q : j ⟶[TopCat.{v}] k) (l : J) :
    (eComp TopCat.{v} i j k (p, q)).1 l = if l ≤ j then p.1 l else q.1 l := by
  change max (p.1 l) (q.1 l) = _
  split_ifs with hl
  · rcases hl.eq_or_lt with rfl | hl
    · exact max_eq_left (unitInterval.le_one'.trans_eq p.2.2.1.symm)
    · have hq : q.1 l = 0 := by_contra fun h => hl.not_ge (q.2.2.2 l h).1
      exact max_eq_left (hq.trans_le unitInterval.nonneg')
  · have hp : p.1 l = 0 := by_contra fun h => hl (p.2.2.2 l h).2
    exact max_eq_right (hp.trans_le unitInterval.nonneg')

open scoped Classical in
/-- The space of morphisms from `i` to `j` is the cube with one coordinate for every element
strictly between `i` and `j`. -/
theorem nonempty_homeomorph {i j : J} (h : i < j) :
    Nonempty ((i ⟶[TopCat.{v}] j) ≃ₜ ({k // i < k ∧ k < j} → unitInterval)) := by
  refine ⟨{ toFun p k := p.1 k.1
            invFun t := ⟨fun k => if hk : i < k ∧ k < j then t ⟨k, hk⟩ else if k = i ∨ k = j then 1 else 0,
              by simp, by simp, fun k hk => ?_⟩
            left_inv p := Subtype.ext (funext fun k => ?_)
            right_inv t := funext fun k => dif_pos k.2
            continuous_toFun := continuous_pi fun k => Cube.continuous_apply k.1
            continuous_invFun := Continuous.subtype_mk (continuous_pi fun k => ?_) _ }⟩
  · by_contra hk'
    refine hk ((dif_neg fun h' => hk' ⟨h'.1.le, h'.2.le⟩).trans (if_neg ?_))
    rintro (rfl | rfl)
    · exact hk' ⟨le_rfl, h.le⟩
    · exact hk' ⟨h.le, le_rfl⟩
  · by_cases hk : i < k ∧ k < j
    · exact dif_pos hk
    · refine (dif_neg hk).trans ?_
      split_ifs with hk'
      · rcases hk' with rfl | rfl
        · exact p.2.1.symm
        · exact p.2.2.1.symm
      · by_contra hp
        have := p.2.2.2 k (Ne.symm hp)
        exact hk ⟨lt_of_le_of_ne this.1 fun e => hk' (Or.inl e.symm),
          lt_of_le_of_ne this.2 fun e => hk' (Or.inr e)⟩
  · by_cases hk : i < k ∧ k < j
    · simpa [hk] using continuous_apply _
    · simpa [hk] using continuous_const

/-- The restriction along a monotone map is the composition with the functor of simplicial
thickenings. -/
theorem toSimplicialFunctor_restrict {C : Type u} [EnrichedCategory TopCat.{v} C]
    (F : CoherentDiagram K C) (f : J →o K) (hf : ∀ k, (f ⁻¹' {k}).Finite) :
    (F.restrict f hf).toSimplicialFunctor =
      (SimplicialThickening.functor f).comp SSet.{v} F.toSimplicialFunctor := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  ext n σ
  refine (TopCat.toSSetObjEquiv _ n).injective (ContinuousMap.ext fun x => ?_)
  exact congrArg (F.map (f i.as) (f j.as)) (Cube.ofChain_image f hf σ
    (((SimplicialThickening.functor f).map i j).app n σ) (fun _ => rfl) x).symm

section Monoid

variable (M : Type) [TopologicalSpace M] [Monoid M] [ContinuousMul M]

/-- A topological monoid as a topological category with one object. -/
@[reducible] def ofMonoid : EnrichedCategory TopCat.{0} Unit where
  Hom _ _ := TopCat.of M
  id _ := TopCat.ofHom ⟨fun _ => 1, continuous_const⟩
  comp _ _ _ := TopCat.ofHom ⟨fun p => p.1 * p.2, continuous_mul⟩
  id_comp _ _ := by ext f; exact one_mul (f : M)
  comp_id _ _ := by ext f; exact mul_one (f : M)
  assoc _ _ _ _ := by ext f; exact mul_assoc (f.1 : M) f.2.1 f.2.2

variable {M}

/-- In a diagram of shape `{0 < 1 < 2}` the path from `0` to `2` ends at the product. -/
theorem map_eq_mul (F : @CoherentDiagram (Fin 3) _ Unit (ofMonoid M)) (p : Cube (0 : Fin 3) 1)
    (q : Cube (1 : Fin 3) 2) :
    letI := ofMonoid M
    (F.map 0 2 (p.comp q) : M) = F.map 0 1 p * F.map 1 2 q :=
  letI := ofMonoid M
  ConcreteCategory.congr_hom (F.map_comp 0 1 2) (p, q)

/-- The family of morphisms given by two elements and a path. -/
def family (f g : M) (γ : C(unitInterval, M)) : ∀ i j : Fin 3, Cube i j → M
  | 0, 1, _ => f
  | 1, 2, _ => g
  | 0, 2, p => γ (p.1 1)
  | _, _, _ => 1

/-- Two elements and a path that ends at their product are a diagram of shape `{0 < 1 < 2}`. -/
theorem exists_diagram (f g : M) (γ : C(unitInterval, M)) (h : γ 1 = f * g) :
    letI := ofMonoid M
    ∃ F : CoherentDiagram (Fin 3) Unit, (∀ p, (F.map 0 1 p : M) = f) ∧
      (∀ p, (F.map 1 2 p : M) = g) ∧ ∀ p : Cube (0 : Fin 3) 2, (F.map 0 2 p : M) = γ (p.1 1) := by
  let := ofMonoid M
  have hc : ∀ i j, Continuous (family f g γ i j) := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first | exact continuous_const | exact γ.continuous.comp (Cube.continuous_apply 1)
  have hid : ∀ i, family f g γ i i (Cube.id i) = 1 := by
    intro i
    fin_cases i <;> rfl
  have hcomp : ∀ i j k (p : Cube i j) (q : Cube j k),
      family f g γ i k (p.comp q) = family f g γ i j p * family f g γ j k q := by
    intro i j k p q
    rcases p.le.eq_or_lt with rfl | hij
    · rw [Cube.eq_id p, Cube.id_comp, hid, one_mul]
    rcases q.le.eq_or_lt with rfl | hjk
    · rw [Cube.eq_id q, Cube.comp_id, hid, mul_one]
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    obtain rfl : k = 2 := by omega
    exact (congrArg γ ((congrArg (· ⊔ q.1 1) p.2.2.1).trans (sup_eq_left.2 unitInterval.le_one'))).trans h
  exact ⟨{ obj _ := (), map i j := TopCat.ofHom ⟨family f g γ i j, hc _ _⟩
           map_id i := by ext; exact hid i
           map_comp i j k := by ext p; exact hcomp i j k p.1 p.2 },
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The point of the square of `0 < 2` with the coordinate `t`. -/
def point (t : unitInterval) : Cube (0 : Fin 3) 2 :=
  ⟨![1, t, 1], rfl, rfl, fun k _ => ⟨Fin.zero_le k, Fin.le_last k⟩⟩

theorem continuous_point : Continuous point :=
  Continuous.subtype_mk (continuous_pi fun k => by
    fin_cases k
    exacts [continuous_const, continuous_id, continuous_const]) _

/-- A point of the cube is determined by the coordinates strictly between the ends. -/
theorem cube_ext {J : Type} [LinearOrder J] {i j : J} {p q : Cube i j}
    (h : ∀ k, i < k → k < j → p.1 k = q.1 k) : p = q := by
  refine Subtype.ext (funext fun k => ?_)
  by_cases hk : k = i
  · rw [hk, p.2.1, q.2.1]
  by_cases hk' : k = j
  · rw [hk', p.2.2.1, q.2.2.1]
  by_cases hp : p.1 k = 0
  · by_cases hq : q.1 k = 0
    · rw [hp, hq]
    · exact h k (lt_of_le_of_ne (q.2.2.2 k hq).1 (Ne.symm hk)) (lt_of_le_of_ne (q.2.2.2 k hq).2 hk')
  · exact h k (lt_of_le_of_ne (p.2.2.2 k hp).1 (Ne.symm hk)) (lt_of_le_of_ne (p.2.2.2 k hp).2 hk')

variable (M) in
/-- The diagrams of shape `{0 < 1 < 2}` in a topological monoid correspond to the triples of two
elements and a path that ends at their product. -/
theorem nonempty_equiv :
    letI := ofMonoid M
    Nonempty (CoherentDiagram (Fin 3) Unit ≃
      {x : M × M × C(unitInterval, M) // x.2.2 1 = x.1 * x.2.1}) := by
  let := ofMonoid M
  let p : Cube (0 : Fin 3) 1 := ⟨![1, 1, 0], rfl, rfl, fun k hk => by
    fin_cases k
    · decide
    · decide
    · exact absurd rfl hk⟩
  let q : Cube (1 : Fin 3) 2 := ⟨![0, 1, 1], rfl, rfl, fun k hk => by
    fin_cases k
    · exact absurd rfl hk
    · decide
    · decide⟩
  refine ⟨.ofBijective (fun F => ⟨⟨F.map 0 1 p, F.map 1 2 q,
    ⟨fun t => F.map 0 2 (point t), by exact (F.map 0 2).hom.continuous.comp continuous_point⟩⟩, ?_⟩)
    ⟨fun F G h => ?_, fun x => ?_⟩⟩
  · refine Eq.trans ?_ (map_eq_mul F p q)
    exact congrArg (F.map 0 2) (cube_ext fun k h0 h2 => by
      obtain rfl : k = 1 := by omega
      exact (sup_idem (1 : unitInterval)).symm)
  · have h1 : (F.map 0 1 p : M) = G.map 0 1 p := congrArg (·.1.1) h
    have h2 : (F.map 1 2 q : M) = G.map 1 2 q := congrArg (·.1.2.1) h
    have h3 (t) : (F.map 0 2 (point t) : M) = G.map 0 2 (point t) := congrArg (·.1.2.2 t) h
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
    ext r
    rcases (Cube.le r).eq_or_lt with rfl | hij
    · rw [Cube.eq_id r]
      exact (ConcreteCategory.congr_hom (F.map_id i) PUnit.unit).trans
        (ConcreteCategory.congr_hom (G.map_id i) PUnit.unit).symm
    · have hc : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 2 := by omega
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [show r = p from cube_ext fun k _ _ => by omega]
        exact h1
      · rw [show r = q from cube_ext fun k _ _ => by omega]
        exact h2
      · rw [show r = point (r.1 1) from cube_ext fun k _ _ => by
          obtain rfl : k = 1 := by omega
          rfl]
        exact h3 _
  · obtain ⟨F, hf, hg, h⟩ := exists_diagram x.1.1 x.1.2.1 x.1.2.2 x.2
    exact ⟨F, Subtype.ext (Prod.ext (hf p) (Prod.ext (hg q)
      (ContinuousMap.ext fun t => h (point t))))⟩

/-- A diagram of shape `{0 < 1 < 2}` need not commute: for the real numbers with their
multiplication the elements `1`, `1` and the path from `0` to `1` are one. -/
theorem exists_not_commutative :
    letI := ofMonoid ℝ
    ∃ F : CoherentDiagram (Fin 3) Unit, (∀ p, (F.map 0 1 p : ℝ) = (1 : ℝ)) ∧
      (∀ p, (F.map 1 2 p : ℝ) = (1 : ℝ)) ∧ ∃ p : Cube (0 : Fin 3) 2, (F.map 0 2 p : ℝ) = (0 : ℝ) := by
  obtain ⟨F, hf, hg, h⟩ := exists_diagram (1 : ℝ) 1 ⟨Subtype.val, continuous_subtype_val⟩ (one_mul 1).symm
  exact ⟨F, hf, hg, ⟨![1, 0, 1], rfl, rfl, fun k _ => ⟨Fin.zero_le k, Fin.le_last k⟩⟩, h _⟩

/-- The restriction of a diagram of shape `{0 < 1 < 2}` to `{0 < 2}` has the start of the path as
its morphism, and not the product: for the real numbers with their multiplication, the elements `1`,
`1` and the path from `0` to `1` it is `0`. -/
theorem exists_restrict_eq_zero :
    letI := ofMonoid ℝ
    ∃ F : CoherentDiagram (Fin 3) Unit, (∀ p, (F.map 0 1 p : ℝ) = (1 : ℝ)) ∧
      (∀ p, (F.map 1 2 p : ℝ) = (1 : ℝ)) ∧ ∀ p : Cube (0 : Fin 2) 1,
        ((F.restrict (Fin.succAboveOrderEmb 1).toOrderHom fun _ => Set.toFinite _).map 0 1 p : ℝ) =
          (0 : ℝ) := by
  obtain ⟨F, hf, hg, h⟩ := exists_diagram (1 : ℝ) 1 ⟨Subtype.val, continuous_subtype_val⟩ (one_mul 1).symm
  let f : Fin 2 →o Fin 3 := (Fin.succAboveOrderEmb 1).toOrderHom
  refine ⟨F, hf, hg, fun p => ?_⟩
  have h0 : (p.map f fun _ => Set.toFinite _).1 1 = 0 :=
    (Finset.sup_eq_bot_iff _ _).2 fun l hl =>
      absurd ((Set.Finite.mem_toFinset _).1 hl) (Fin.succAbove_ne 1 l)
  have h1 := h (p.map f fun _ => Set.toFinite _)
  rw [h0] at h1
  exact h1

end Monoid

end Published2.CoherentDiagramTests
