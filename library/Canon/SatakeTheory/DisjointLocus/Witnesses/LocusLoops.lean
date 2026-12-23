import Canon.Lemmas.LanglandsTheory.HalfTwist.PartLoopsOnCurve
import Canon.SatakeTheory.DisjointLocus.Witnesses.LocusPoints

/-!
# Loops over the disjoint locus

At each point over the disjoint locus whose chain is on the curve starts a loop over the locus that
changes the signs of the roots.

## Main result

* `SatakeTheory.DisjointLocusSanity.exists_loop`: loops that change the signs of roots.
-/

noncomputable section

namespace SatakeTheory.DisjointLocusSanity

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement LanglandsTheory
  LanglandsStatement.HeckeActionOperad

/-- The parts of a single object have no maps but identities. -/
theorem subOperation_edge_eq {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}
    {σ : ComposableArrows O 0} (e : (nerve (SubOperation π σ)) _⦋1⦌) :
    e = (nerve _).σ 0 ((nerve _).δ 1 e) := by
  have h : e.obj 0 = e.obj 1 := by
    have f : SubOperation.Hom (e.obj 0) (e.obj 1) := e.map (homOfLE (by simp))
    have key : ∀ (x y : SubOperation π σ) (f : SubOperation.Hom x y), x = y := by
      rintro ⟨a, b, c, _, _, r⟩ ⟨a', b', c', _, _, r'⟩ ⟨h₁, h₂, h₃, h₄⟩
      dsimp only at h₁ h₂ h₃ h₄
      obtain rfl := Subsingleton.elim (α := Fin 1) a a'
      obtain rfl := Subsingleton.elim (α := Fin 1) b b'
      obtain rfl := Subsingleton.elim (α := Fin 1) c c'
      have h₅ : σ.map (homOfLE h₃) = 𝟙 _ := σ.map_id _
      rw [h₅, positionMap_id] at h₄
      obtain rfl := Option.some_injective _ h₄
      rfl
    exact key _ _ f
  refine ComposableArrows.ext₁ rfl h.symm (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio @χ} {P : HeckeActionOperad.{u + 1}}

omit [CharZero k] in
/-- Whether a point is over the locus depends on its chain and on its operation. -/
theorem mem_disjointLocus_of_eq {v w : (underPoints @χ hχ P) _⦋0⦌}
    (h₁ : underPoints.chain w = underPoints.chain v)
    (h₂ : underPoints.operation w = underPoints.operation v)
    (hv : v ∈ (disjointLocus @χ hχ P).obj _) : w ∈ (disjointLocus @χ hχ P).obj _ := by
  have key : ∀ {c c' : HeckeChain @χ hχ} {f : P ⟶ ((HeckeChain.toBase @χ hχ).obj c).1.tgt}
      {f' : P ⟶ ((HeckeChain.toBase @χ hχ).obj c').1.tgt}, c' = c → HEq f' f →
        AreColoursDisjoint c f → AreColoursDisjoint c' f' := by
    rintro c _ f f' rfl h hc
    exact eq_of_heq h ▸ hc
  refine (vertex_mem_fullSubcomplex_iff _).2 (key h₁ ?_ ((vertex_mem_fullSubcomplex_iff _).1 hv))
  exact (comp_eqToHom_heq _ _).trans ((h₂ ▸ HEq.rfl :
    HEq (underPoints.operation w).tgt.hom (underPoints.operation v).tgt.hom).trans
      (comp_eqToHom_heq _ _).symm)

omit [CharZero k] in
/-- At a point over the locus whose chain is on the curve starts a loop over the locus that changes
the signs of the roots. -/
theorem exists_loop {v : (underPoints @χ hχ P) _⦋0⦌} (h : v ∈ (disjointLocus @χ hχ P).obj _)
    {A : RootedGlobalChain.{u, u + 1} L} (hv : underPoints.chain v = .left A) :
    ∃ ε : (disjointLocus @χ hχ P : SSet.{u + 1}) _⦋1⦌,
      (disjointLocus @χ hχ P : SSet.{u + 1}).δ 1 ε = ⟨v, h⟩ ∧
      (disjointLocus.toOperation @χ hχ P).app _ ε =
        (nerve (UnderOperation P)).σ 0 ((disjointLocus.toOperation @χ hχ P).app _ ⟨v, h⟩) ∧
      IsGlobalNegationLoop @χ hχ ((disjointLocus.toPoint @χ hχ P).app _ ε) := by
  let r₁ := nerveMap (operationImage (Under.forget P) HeckeActionOperad.toFinPtd)
  let r₂ := globalOperations @χ hχ
  let o := pullback.fst r₁ r₂
  obtain ⟨e, ⟨he₁, he₂, B, f, hf, hc⟩, hδ, hω⟩ := exists_isGlobalNegationLoop @χ hχ
    ((pullback.snd r₁ r₂).app _ v) A (ComposableArrows.ext₀ hv)
  obtain ⟨ε, h₁, rfl⟩ := exists_pullback_app (r₁ := r₁) (r₂ := r₂) (n := 1)
    ((nerve _).σ 0 (o.app _ v)) e ((SSet.σ_naturality_apply r₁ 0 _).trans ((congrArg
      ((nerve HeckeOperation.{u}).σ 0) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := r₁) (g := r₂)) (op ⦋0⦌)) v)).trans hω.symm))
  obtain rfl : (underPoints @χ hχ P).δ 1 ε = v := pullback_app_ext
    ((SSet.δ_naturality_apply o 1 ε).trans
      ((congrArg _ h₁).trans (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _)))
    ((SSet.δ_naturality_apply (pullback.snd r₁ r₂) 1 ε).trans hδ)
  refine ⟨⟨ε, mem_fullSubcomplex_of_edge (SSet.Edge.mk' ε) ((vertex_mem_fullSubcomplex_iff _).1 h)
    ((vertex_mem_fullSubcomplex_iff _).1 (mem_disjointLocus_of_eq ?_ ?_ h))⟩, rfl, h₁,
      he₁, he₂, B, f, hf, hc⟩
  · let C : underPoints @χ hχ P ⟶ nerve (HeckeChain @χ hχ) :=
      pullback.snd _ _ ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toChains @χ hχ
    have key (i : Fin 2) : underPoints.chain ((underPoints @χ hχ P).δ i ε) = .left B := by
      refine (congrArg ComposableArrows.left ((SSet.δ_naturality_apply C i ε).trans
        (congrArg ((nerve (HeckeChain @χ hχ)).δ i) hc))).trans ?_
      fin_cases i <;> rfl
    exact (key 0).trans (key 1).symm
  · refine congrArg ComposableArrows.left ((SSet.δ_naturality_apply o 0 ε).trans
      ((congrArg _ h₁).trans (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _)))

end SatakeTheory.DisjointLocusSanity

end
