/-
Proof of the symmetries of modified 6j-symbols.
-/
import Canon.RelativeModular.Spherical.ModifiedSixJ.Statements
import Canon.Lemmas.ModifiedTrace.Pairwise.RelativeSpherical
import Canon.Lemmas.ModifiedTrace.Pairwise.SixJInvariance

/-!
# Proof of the symmetries of modified 6j-symbols

The generic simple objects of a graded category with semisimple generic degrees form a pairwise
ambidextrous family with the values of an ambidextrous trace.
A graph coloured by them alone has only stable colours, and for a decomposable grading in which
every degree can be moved off the small set by a generic simple object they have shifts, so that
every colour is stable.
-/

namespace RelativeModular

open CategoryTheory CategoryTheory.Limits MonoidalCategory PivotalCategoryB StringDiagram

universe w₁ w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]

variable {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → k}

omit [AddCommGroup G] in
/-- Two cuts at generic simple colours of one graph that has no other colours give the same
number. -/
private theorem cutValue_eq_of_isColouredBy
    (h : ModifiedTrace.IsPairwiseAmbidextrous k (IsGenericSimple k 𝒞 X) d)
    {P P' : MarkedDrawing C} (hP : IsGenericSimple k 𝒞 X P.edge.1)
    (hP' : IsGenericSimple k 𝒞 X P'.edge.1) (hG : P.SameGraph P')
    (hcol : P.IsColouredBy (IsGenericSimple k 𝒞 X)) : P.cutValue k d = P'.cutValue k d :=
  h.cutValue_eq_of_stable (fun ⟨r, f, g, hfac, e, he, hu⟩ =>
    h.not_isUnstable (hcol r f g hfac.symm e he) hu) hP hP' hG

omit [MonoidalLinear k C] in
/-- The generic simple objects have shifts when objects are sums of homogeneous ones and for every
degree and generic simple `V` some generic simple `U` moves the degree off `X` with `Uᘁ ⊗ V`
non-zero. -/
private theorem hasShifts_of_abundant (h𝒞 : IsGrading 𝒞)
    (hs : ∀ g, g ∉ X → FurtherTheory.IsSemisimpleClass k (𝒞 g))
    (hdec : ∀ V : C, ∃ (n : ℕ) (g : Fin n → G) (W : Fin n → C) (b : Bicone W),
      b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, 𝒞 (g i) (W i))
    (habund : ∀ (g : G) (V : C), IsGenericSimple k 𝒞 X V → ∃ (e : G) (U : C),
      g + e ∉ X ∧ 𝒞 e U ∧ IsGenericSimple k 𝒞 X U ∧ ¬IsZero ((Uᘁ : C) ⊗ V)) :
    ModifiedTrace.HasShifts (fun V => IsGenericSimple k 𝒞 X V) := by
  have hsum : ∀ W : C, ∃ (n : ℕ) (g : Fin n → G) (Q : Fin n → C) (a : ∀ l, W ⟶ Q l)
      (b : ∀ l, Q l ⟶ W), ∑ l, a l ≫ b l = 𝟙 W ∧ ∀ l, 𝒞 (g l) (Q l) := fun W =>
    match hdec W with
    | ⟨n, g, Q, b, hW, ⟨hb⟩, hQ⟩ =>
      hW ▸ ⟨n, g, Q, b.π, b.ι, IsBilimit.total hb, hQ⟩
  refine ModifiedTrace.hasShifts_of_grading h𝒞 hsum And.right
    (fun hg hP => splitsThrough_of_isSemisimpleClass hg (hs _ hg) hP)
    (fun hV hW f hf => hV.isIso_of_ne_zero h𝒞 hs hW f hf) fun g V hV => ?_
  obtain ⟨e, U, hge, heU, hU, hUV⟩ := habund g V hV
  exact ⟨e, U, hge, heU, hU, fun hz => hUV ((IsZero.iff_id_eq_zero _).2 hz)⟩

/-- **Tetrahedral symmetry of modified 6j-symbols.** The proof of
`RelativeModular.modifiedSixJ_symmetric`.

Route: the source deduces all parts from isotopy invariance of the cut graph, that is, from the
functor on coloured ribbon graphs and from the independence of the edge that is cut. Part (a) is
proved by a renormalised invariant of layered drawings. The moves of the sphere do not change it
(`ModifiedTrace.IsPairwiseAmbidextrous.renormalizedValue_eq_of_sphereMove`), and every cut has it as
its value (`ModifiedTrace.IsPairwiseAmbidextrous.cutValue_eq_of_stable`). This needs the colours to
be stable, which generic simple ones are by ambidexterity alone, and arbitrary ones are by shifts in
the grading (`ModifiedTrace.hasShifts_of_grading`), which is where abundance enters. In part (b) the
same invariant shows that every cut of the tetrahedral graph gives the symbol
(`ModifiedTrace.IsPairwiseAmbidextrous.cutValue_eq_modifiedSixJ_of_sameGraph`), and the cyclic
isomorphisms of the multiplicity spaces make one vector at each vertex enough
(`CategoryTheory.PivotalCategoryB.TetrahedralLabelling.bijective_symmetrized`). The rest of (b) and
part (c) are proved without it. That the generic simple objects and their dimension are
trivalent-ambidextrous, the law for trivalent graphs that the source assumes, is
`ModifiedTrace.IsPairwiseAmbidextrous.isTrivalentAmbidextrous`. The tetrahedral graph cut open is
computed as a composite of four bent vertices, the reversal of an edge conjugates it
(`FurtherTheory.IsTrivalentAmbidextrous.modifiedSixJ_reverse`), and two applications of this law
give the rotations of orders three and two, which generate the alternating group on four letters
(`FurtherTheory.IsTrivalentAmbidextrous.isRelabelInvariant`); a relabelled symmetrised family is
symmetrised, its condition being that of the family at the rotated arguments.

Departure: the source puts an isomorphism on every edge and proves that such coupons can be removed.
Here the reversal of an edge applies the pivotal isomorphism to the vector at one of its vertices,
and no lemma on coupons of valence two is used. -/
theorem modifiedSixJ_symmetric_proved (𝒞 : G → ObjectProperty C) (X : Set G) (d : C → k)
    (h𝒞 : IsGrading 𝒞) (hX : IsSmallSymmetric X)
    (hs : ∀ g, g ∉ X → FurtherTheory.IsSemisimpleClass k (𝒞 g))
    (hd : ∃ t : ∀ V : C, (V ⟶ V) →ₗ[k] k,
      FurtherTheory.IsAmbidextrousTrace k (IsGenericSimple k 𝒞 X) t ∧
        ∀ V, IsGenericSimple k 𝒞 X V → t V (𝟙 V) = d V ∧ d (Vᘁ : C) = d V) :
    (∀ P P' : MarkedDrawing C, IsGenericSimple k 𝒞 X P.edge.1 →
      IsGenericSimple k 𝒞 X P'.edge.1 → P.SameGraph P' →
        (P.IsColouredBy (IsGenericSimple k 𝒞 X) ∨
          (∀ V : C, ∃ (n : ℕ) (g : Fin n → G) (W : Fin n → C) (b : Bicone W),
            b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, 𝒞 (g i) (W i)) ∧
          ∀ (g : G) (V : C), IsGenericSimple k 𝒞 X V → ∃ (e : G) (U : C),
            g + e ∉ X ∧ 𝒞 e U ∧ IsGenericSimple k 𝒞 X U ∧ ¬IsZero ((Uᘁ : C) ⊗ V)) →
          P.cutValue k d = P'.cutValue k d) ∧
    ∀ L : TetrahedralLabelling C,
      (∀ (a b : Fin 4) (hab : a ≠ b), IsGenericSimple k 𝒞 X (L.edgeEnd a b hab).1) →
      (∀ t : Fin 4 → alternatingGroup (Fin 4), (∀ v, (t v).1 0 = v) →
        Function.Bijective
          (fun (x : {x : ∀ τ, L.multiplicitySpace τ // L.IsSymmetrized x}) (v : Fin 4) =>
            x.1 (t v)) ∧
        ∃ Φ : MultilinearMap k (fun v => L.multiplicitySpace (t v)) k,
          ∀ x, L.IsSymmetrized x →
            L.modifiedSixJ k (IsGenericSimple k 𝒞 X) d x = Φ fun v => x (t v)) ∧
      ∀ x, L.IsSymmetrized x →
        (∀ P : MarkedDrawing C, IsGenericSimple k 𝒞 X P.edge.1 →
          (L.tetrahedralGraph x).SameGraph P →
            P.cutValue k d = L.modifiedSixJ k (IsGenericSimple k 𝒞 X) d x) ∧
        (∀ s : Sym2 (Fin 4), (L.reverse s).IsSymmetrized (L.reverseVectors s x) ∧
          (L.reverse s).modifiedSixJ k (IsGenericSimple k 𝒞 X) d (L.reverseVectors s x) =
            L.modifiedSixJ k (IsGenericSimple k 𝒞 X) d x) ∧
        ∀ σ : alternatingGroup (Fin 4), (L.relabel σ).IsSymmetrized (fun τ => x (σ * τ)) ∧
          (L.relabel σ).modifiedSixJ k (IsGenericSimple k 𝒞 X) d (fun τ => x (σ * τ)) =
            L.modifiedSixJ k (IsGenericSimple k 𝒞 X) d x := by
  obtain ⟨t, ht, hd⟩ := hd
  have hp := ht.isPairwiseAmbidextrous (d := d) (fun _ hV => hV.1)
    (fun _ hV => hV.rightDual hX h𝒞) fun V hV => ⟨(hd V hV).1.symm, (hd V hV).2⟩
  constructor
  · rintro P P' hP hP' hG (hcol | ⟨hdec, habund⟩)
    · exact cutValue_eq_of_isColouredBy hp hP hP' hG hcol
    · exact hp.cutValue_eq_of_sameGraph (hasShifts_of_abundant h𝒞 hs hdec habund) hP hP' hG
  intro L hL
  have ht := hp.isTrivalentAmbidextrous
  refine ⟨fun t h0 => ⟨L.bijective_symmetrized (k := k) t h0, ht.exists_multilinearMap L hL t h0⟩,
    fun x hx => ⟨fun P hP hG => hp.cutValue_eq_modifiedSixJ_of_sameGraph hL x hP hG,
      fun s => ⟨TetrahedralLabelling.IsSymmetrized.reverseVectors L hx s,
        ht.modifiedSixJ_reverse L hL s x⟩,
      fun σ => ⟨fun τ => ?_, ht.isRelabelInvariant σ L hL x hx⟩⟩⟩
  exact hx (σ * τ)

end RelativeModular
