import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Copies
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CrossingCalculusExists
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.OpenPosition
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.TrivialCurves
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.UnionRearrange
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ValueUnion

/-!
# The product of classes given by unions

The value of the union of two irreducible diagrams in general position depends on their classes
only. Extended bilinearly it is a product on formal sums of classes, for which the value of a
union is the product of the values.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open CurveDiagram

variable {S : MarkedSurface} {A A' B B' D : CurveDiagram S}

namespace CurveDiagram

lemma isIsotopic_of_mk_eq (h : (Quot.mk _ A : DiagramClass S) = Quot.mk _ B) : A.IsIsotopic B :=
  (Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- Irreducibility is invariant under isotopy. -/
lemma IsIrreducible.of_isIsotopic (hA : A.IsIrreducible) (h : A.IsIsotopic B) :
    B.IsIrreducible := by
  obtain ⟨hB, ε, hε⟩ := h.exists_matching hA.1
  refine IsIrreducible.of_single_isIsotopic
    (fun {_ _} hB _ h _ => exists_disc_of_isIsotopic hB h) hA hB fun k => ⟨ε.symm k, ?_⟩
  have := hε.single_isIsotopic (ε.symm k)
  rw [ε.apply_symm_apply] at this
  exact Relation.EqvGen.symm _ _ this

/-- The value of an irreducible diagram is its class. -/
lemma IsIrreducible.crossinglessValue_eq (hA : A.IsIrreducible) :
    A.crossinglessValue = Finsupp.single (Quot.mk _ A) 1 := by
  classical
  have hno : ∀ i, ¬A.IsTrivialLoop i := fun i ⟨hi, hd⟩ => by
    rcases hd with ⟨f, h1, h2, h3⟩ | ⟨f, h1, h2, h3⟩ <;>
      exact hA.2 i ⟨f, h1, h2, by simp [hi, h3]⟩
  have h1 : ∀ i, A.curveFactor i = 1 := fun i => by
    have h := hno i
    simp only [IsTrivialLoop, not_and, not_or] at h
    cases hi : A.isArc i
    · simp [curveFactor, hi, h hi]
    · have : ¬A.BoundsDisc i 0 := fun ⟨f, h1, h2, h3⟩ => hA.2 i ⟨f, h1, h2, by simp [hi, h3]⟩
      simp [curveFactor, hi, this]
  rw [crossinglessValue, Finset.prod_eq_one fun i _ => h1 i]
  congr 1
  refine Quot.sound (IsIsotopic.of_image_eq ?_)
  rw [image_withoutTrivialLoops]
  simp [hno, CurveDiagram.image]

/-- A diagram without crossings that is not irreducible has a curve bounding a disc with few
marked points. -/
lemma IsCrossingless.exists_trivial (hA : A.IsCrossingless) (h : ¬A.IsIrreducible) :
    ∃ i, A.isArc i = true ∧ A.BoundsDisc i 0 ∨
      A.isArc i = false ∧ (A.BoundsDisc i 0 ∨ A.BoundsDisc i 1) := by
  simp only [IsIrreducible, hA, true_and, not_forall, not_not] at h
  obtain ⟨i, f, h1, h2, h3⟩ := h
  refine ⟨i, ?_⟩
  cases hi : A.isArc i
  · rw [hi, cond_false] at h3
    refine .inr ⟨rfl, ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h3 with e | e
    exacts [.inl ⟨f, h1, h2, e⟩, .inr ⟨f, h1, h2, e⟩]
  · rw [hi, cond_true] at h3
    exact .inl ⟨rfl, f, h1, h2, Nat.le_zero.1 h3⟩

end CurveDiagram

variable (hS₁ : ¬S.HasOncePuncturedSphereComponent)

/-- The value of a union of two diagrams without crossings depends on their classes only. -/
theorem value_union_eq_of_isotopic (hA : A.IsCrossingless) (hB : B.IsCrossingless)
    (hAA : A.IsIsotopic A') (hBB : B.IsIsotopic B') (h : A.IsInGeneralPosition B)
    (h' : A'.IsInGeneralPosition B') : h.union.value = h'.union.value := by
  have hS := crossingCalculus S
  have hB' := (hS.crossinglessValue_eq hBB hB).1
  obtain ⟨A'', hiso, hA'', g, g'⟩ := exists_isotopic_isInGeneralPosition₂ B' hA hB
  calc h.union.value = h.symm.union.value := (hS.value_union_symm h).symm
    _ = g.union.value := hS.value_union_eq_of_isIsotopic hB hA hiso h.symm g
    _ = g.symm.union.value := (hS.value_union_symm g).symm
    _ = g'.symm.union.value :=
      hS.value_union_eq_of_isIsotopic hA'' hB hBB g.symm g'.symm
    _ = g'.union.value := hS.value_union_symm g'
    _ = h'.symm.union.value := hS.value_union_eq_of_isIsotopic hB' hA''
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hiso) hAA) g' h'.symm
    _ = h'.union.value := hS.value_union_symm h'

open Classical in
/-- The value of a union in general position of irreducible diagrams of two classes, and zero when
there is none. -/
def classUnion (c d : DiagramClass S) : ClassModule S :=
  if h : ∃ A B : CurveDiagram S, Quot.mk _ A = c ∧ Quot.mk _ B = d ∧ A.IsIrreducible ∧
      B.IsIrreducible ∧ A.IsInGeneralPosition B then
    h.choose_spec.choose_spec.2.2.2.2.union.value
  else 0

/-- The bilinear extension of the value of unions. -/
def unionProduct : ClassModule S →ₗ[ℤ] ClassModule S →ₗ[ℤ] ClassModule S :=
  Finsupp.linearCombination ℤ fun c => Finsupp.linearCombination ℤ (classUnion c)

@[simp]
lemma unionProduct_single (c d : DiagramClass S) :
    unionProduct (Finsupp.single c 1) (Finsupp.single d 1) = classUnion c d := by
  simp [unionProduct]


lemma classUnion_mk (hA : A.IsIrreducible) (hB : B.IsIrreducible) (h : A.IsInGeneralPosition B) :
    classUnion (Quot.mk _ A) (Quot.mk _ B) = h.union.value := by
  have hex : ∃ A' B' : CurveDiagram S, Quot.mk _ A' = (Quot.mk _ A : DiagramClass S) ∧
      Quot.mk _ B' = (Quot.mk _ B : DiagramClass S) ∧ A'.IsIrreducible ∧ B'.IsIrreducible ∧
      A'.IsInGeneralPosition B' := ⟨A, B, rfl, rfl, hA, hB, h⟩
  rw [classUnion, dif_pos hex]
  obtain ⟨e₁, e₂, i₁, i₂, g⟩ := hex.choose_spec.choose_spec
  exact value_union_eq_of_isotopic i₁.1 i₂.1 (isIsotopic_of_mk_eq e₁)
    (isIsotopic_of_mk_eq e₂) g h

lemma classUnion_comm (c d : DiagramClass S) : classUnion c d = classUnion d c := by
  by_cases h : ∃ A B : CurveDiagram S, Quot.mk _ A = c ∧ Quot.mk _ B = d ∧ A.IsIrreducible ∧
      B.IsIrreducible ∧ A.IsInGeneralPosition B
  · obtain ⟨A, B, rfl, rfl, hA, hB, hg⟩ := h
    rw [classUnion_mk hA hB hg, classUnion_mk hB hA hg.symm,
      (crossingCalculus S).value_union_symm]
  · rw [classUnion, dif_neg h, classUnion,
      dif_neg fun ⟨A, B, e₁, e₂, hA, hB, hg⟩ => h ⟨B, A, e₂, e₁, hB, hA, hg.symm⟩]

/-- The product is commutative. -/
lemma unionProduct_comm (x y : ClassModule S) : unionProduct x y = unionProduct y x := by
  have : (unionProduct : ClassModule S →ₗ[ℤ] ClassModule S →ₗ[ℤ] ClassModule S) =
      unionProduct.flip :=
    Finsupp.lhom_ext' fun c => LinearMap.ext_ring (Finsupp.lhom_ext' fun d => LinearMap.ext_ring (by
      simpa using classUnion_comm c d))
  conv_lhs => rw [this]
  rfl

include hS₁

/-- A rule for the value of a union with irreducible diagrams holds with all diagrams without
crossings. -/
lemma value_union_eq_of_irreducible (T : ClassModule S →ₗ[ℤ] ClassModule S)
    (hT : ∀ G : CurveDiagram S, G.IsIrreducible → ∀ h : A.IsInGeneralPosition G,
      h.union.value = T (Finsupp.single (Quot.mk _ G) 1)) :
    ∀ {B : CurveDiagram S}, B.IsCrossingless → ∀ h : A.IsInGeneralPosition B,
      h.union.value = T B.crossinglessValue := by
  classical
  have hS := crossingCalculus S
  suffices key : ∀ n, ∀ B : CurveDiagram S, B.numCurves = n → B.IsCrossingless →
      ∀ h : A.IsInGeneralPosition B, h.union.value = T B.crossinglessValue from
    fun {B} => key _ B rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hn hB h
  by_cases hirr : B.IsIrreducible
  · rw [hirr.crossinglessValue_eq]
    exact hT B hirr h
  obtain ⟨i, hi⟩ := hB.exists_trivial hirr
  set e := ⇑((Finset.univ.erase i).orderEmbOfFin rfl)
  have he : Function.Injective e := RelEmbedding.injective _
  have hr : range e = {i}ᶜ := by rw [Finset.range_orderEmbOfFin]; ext; simp
  have hie : i ∉ range e := by rw [hr]; simp
  set C := B.single i
  set g := h.select_right he
  set g' := h.single_union he hie
  have hC : C.IsCrossingless := fun a b s hs t ht e' =>
    ⟨Subsingleton.elim (α := Fin 1) _ _, (hB i i s hs t ht e').2⟩
  have himg : h.union.value = g'.union.value := hS.value_eq_of_image_eq (by
    rw [h.image_union, g'.image_union, g.image_union, image_single]
    have : B.image = B.component i ∪ (B.select e he).image := by
      ext x
      simp only [CurveDiagram.image, mem_union, mem_iUnion]
      refine ⟨fun ⟨j, hj⟩ => ?_, fun hx => hx.elim (fun hx => ⟨i, hx⟩) fun ⟨m, hm⟩ => ⟨e m, hm⟩⟩
      by_cases hji : j = i
      · exact .inl (hji ▸ hj)
      · obtain ⟨m, rfl⟩ := hr.ge (show j ∈ ({i}ᶜ : Set _) from hji)
        exact .inr ⟨m, hj⟩
    rw [this, union_left_comm])
  -- the trivial curve multiplies all values by its factor
  have hfac : ∀ c : ℤ, (∀ H : CurveDiagram S, H.IsCrossingless → ∀ h : H.IsInGeneralPosition C,
      h.union.value = c • H.crossinglessValue) → h.union.value = c • g.union.value := fun c hc => by
    rw [himg]
    exact hS.value_union_eq (c • AddMonoidHom.id _) (fun G hG hg => by
      rw [← hS.value_union_symm hg, hc G hG hg.symm]; rfl) g'
  have hlt : (Finset.univ.erase i).card < n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, hn]
    have := i.pos
    omega
  have hrec := ih _ hlt (B.select e he) rfl (hB.select he) g
  rcases hi with ⟨hi, hd⟩ | ⟨hi, hd⟩
  · rw [hfac 0 (fun H hH hh => by
      rw [zero_smul]; exact hS.value_union_monogon hH hC rfl (i := (0 : Fin 1)) hi hd hh),
      zero_smul, crossinglessValue_eq_zero_of_boundsDisc hi hd, map_zero]
  rw [crossinglessValue_eq_smul_select ⟨hi, hd⟩ he hr, map_smul, ← hrec]
  refine hfac _ fun H hH hh => ?_
  by_cases h0 : B.BoundsDisc i 0
  · rw [hS.value_union_loop_zero hH hC rfl (i := (0 : Fin 1)) hi h0 hh]
    simp [curveFactor, hi, h0]
  · rw [hS.value_union_loop_one hS₁ hH hC rfl (i := (0 : Fin 1)) hi (hd.resolve_left h0) hh]
    simp [curveFactor, hi, h0, hd.resolve_left h0]

/-- The value of a union of diagrams without crossings is the product of their values. -/
theorem value_union_eq_unionProduct_of_isCrossingless (hA : A.IsCrossingless)
    (hB : B.IsCrossingless) (h : A.IsInGeneralPosition B) :
    h.union.value = unionProduct A.crossinglessValue B.crossinglessValue := by
  have hS := crossingCalculus S
  have hbase : ∀ {A B : CurveDiagram S}, A.IsIrreducible → B.IsCrossingless →
      ∀ h : A.IsInGeneralPosition B,
        h.union.value = unionProduct (Finsupp.single (Quot.mk _ A) 1) B.crossinglessValue :=
    fun {A B} hA hB => value_union_eq_of_irreducible hS₁ _
      (fun G hG hg => by rw [unionProduct_single, classUnion_mk hA hG hg]) hB
  rw [← hS.value_union_symm h, unionProduct_comm]
  refine value_union_eq_of_irreducible hS₁ _ (fun G hG hg => ?_) hA h.symm
  rw [← hS.value_union_symm hg, hbase hG hB hg.symm, unionProduct_comm]

/-- **The value of a union in general position is the product of the values.** -/
theorem value_union_eq_unionProduct (h : A.IsInGeneralPosition B) :
    h.union.value = unionProduct A.value B.value := by
  have hS := crossingCalculus S
  have hbase : ∀ {A B : CurveDiagram S}, A.IsCrossingless → ∀ h : A.IsInGeneralPosition B,
      h.union.value = unionProduct A.value B.value := fun {A B} hA h => by
    rw [value_of_isCrossingless hA]
    exact hS.value_union_eq (unionProduct A.crossinglessValue).toAddMonoidHom (fun G hG hg =>
      value_union_eq_unionProduct_of_isCrossingless hS₁ hA hG hg) h
  exact hS.value_union_eq (unionProduct A.value).toAddMonoidHom (fun G hG hg => by
    rw [← hS.value_union_symm hg, hbase hG hg.symm, value_of_isCrossingless hG]
    exact unionProduct_comm _ _) h

/-- The product is associative. -/
theorem unionProduct_assoc (x y z : ClassModule S) :
    unionProduct (unionProduct x y) z = unionProduct x (unionProduct y z) := by
  have hS := crossingCalculus S
  have key : ∀ c d e : DiagramClass S, unionProduct (classUnion c d) (Finsupp.single e (1 : ℤ)) =
      unionProduct (Finsupp.single c 1) (classUnion d e) := by
    intro c d e
    by_cases h : (∃ A : CurveDiagram S, Quot.mk _ A = c ∧ A.IsIrreducible) ∧
        (∃ A : CurveDiagram S, Quot.mk _ A = d ∧ A.IsIrreducible) ∧
        ∃ A : CurveDiagram S, Quot.mk _ A = e ∧ A.IsIrreducible
    · obtain ⟨⟨A, rfl, hA⟩, ⟨B₀, rfl, hB₀⟩, E₀, rfl, hE₀⟩ := h
      obtain ⟨B, hB, hBc, hAB⟩ := exists_isotopic_isInGeneralPosition A hB₀.1
      obtain ⟨E, hE, hEc, hU⟩ := exists_isotopic_isInGeneralPosition hAB.union hE₀.1
      rw [Quot.sound hB, Quot.sound hE,
        classUnion_mk hA (hB₀.of_isIsotopic hB) hAB,
        classUnion_mk (hB₀.of_isIsotopic hB) (hE₀.of_isIsotopic hE) (hAB.of_union hU),
        ← (hE₀.of_isIsotopic hE).crossinglessValue_eq, ← hA.crossinglessValue_eq,
        ← value_of_isCrossingless hEc, ← value_of_isCrossingless hA.1,
        ← value_union_eq_unionProduct hS₁ hU,
        ← value_union_eq_unionProduct hS₁ (hAB.assoc hU)]
      refine hS.value_eq_of_image_eq ?_
      rw [hU.image_union, hAB.image_union, (hAB.assoc hU).image_union,
        (hAB.of_union hU).image_union, union_assoc]
    · -- a class without irreducible diagram annihilates
      have h0 : ∀ c, (¬∃ A : CurveDiagram S, Quot.mk _ A = c ∧ A.IsIrreducible) →
          ∀ y : ClassModule S, unionProduct (Finsupp.single c 1) y = 0 := by
        intro c hc y
        have : unionProduct (Finsupp.single c 1) = 0 :=
          Finsupp.lhom_ext' fun d => LinearMap.ext_ring (by
            have : classUnion c d = 0 := dif_neg fun ⟨A, _, e₁, _, hA, _⟩ => hc ⟨A, e₁, hA⟩
            simpa using this)
        rw [this, LinearMap.zero_apply]
      simp only [not_and_or] at h
      rcases h with hc | hd | he
      · rw [h0 c hc, ← unionProduct_single, h0 c hc, map_zero, LinearMap.zero_apply]
      · rw [← unionProduct_single, ← unionProduct_single, h0 d hd, map_zero,
          unionProduct_comm (Finsupp.single c 1), h0 d hd, map_zero,
          LinearMap.zero_apply]
      · rw [← unionProduct_single d e, unionProduct_comm (Finsupp.single d 1), h0 e he,
          map_zero, unionProduct_comm, h0 e he]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single c r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single d s =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | single e t =>
        have e1 : ∀ (a : DiagramClass S) (n : ℤ),
            Finsupp.single a n = n • Finsupp.single a (1 : ℤ) := by simp
        rw [e1 c r, e1 d s, e1 e t]
        simp only [map_smul, LinearMap.smul_apply, unionProduct_single, key c d e]

end Canon.MarkedSurface

end
