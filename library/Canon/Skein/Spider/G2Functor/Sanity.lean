/-
Checks of the interpretations of the G2 spider.
-/
import Canon.Skein.Spider.G2Functor
import Canon.Lemmas.FurtherNotions.G2Fundamental.LoopValue
import Canon.Lemmas.FurtherNotions.G2Spider.BothStrands
import Canon.Lemmas.FurtherNotions.G2Spider.Extension
import Canon.Lemmas.FurtherNotions.G2Spider.Restriction
import Canon.Lemmas.FurtherNotions.G2Spider.Surjective
import Canon.Lemmas.Skein.Spider.G2.Interpretation
import Canon.Lemmas.WebCategory.Bends
import Canon.FurtherNotions.G2Fundamental.Sanity
import Canon.QuantumGroup.GenericParameterFact
import Canon.QuantumGroup.RankTwoFundamental.Sanity
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Canon.Lemmas.Supplements.G2Spider.Uniqueness
import Canon.Lemmas.FurtherNotions.G2Fundamental.SymmetricPairing

/-!
# The interpretations of the G2 spider: values

A signature is of at most one of the two kinds.  The modules of the two strands have the short and
the long fundamental weight as highest weights.

On webs of both kinds of strands an interpretation is a functor on the library's G2 spider.  Over
`ℂ(q)` there is one.  It gives a single strand a module of dimension seven and a double strand one
of dimension fourteen, a loop of a double strand has the value of the source, and a vertex of either
kind is a non-zero invariant.  Caps go to pairings that are symmetric up to the element `K_{2ρ}`.
The two smallest faces with double legs have the values of the spider's relations in all
interpretations.  As in the source, webs give all homomorphisms between
tensor products of the two fundamental modules, and only webs that are equal in the spider give the
same one.  The functor restricts to an interpretation on webs of single strands, and every
interpretation there is such a restriction up to isomorphism.

On webs of single strands an interpretation exists over `ℂ(q)`.  The module of the strand admits no
other value of a loop than that of the source.  In any such interpretation two strands have a module
of dimension forty-nine, so the strand is not sent to the trivial module, cups are not killed, the
invariant of the empty web is the identity, that of a cup is paired by a cap to the value of a loop,
and that of a vertex is non-zero and contracts with a second vertex to the value of a bigon.  The
module of the strand is irreducible and self-dual, has the short fundamental weight as a highest
weight, and its threefold tensor power has a line of invariants.
-/

namespace Skein.G2.FunctorSanity

open CategoryTheory MonoidalCategory QuantumGroup PresentedBicategory Skein PlanarWebSignature
open scoped TensorProduct

noncomputable section

/-- A signature is that of single strands or that of both kinds of strands in at most one way, so
the choice in the definition is none. -/
theorem subsingleton_kind (S : PlanarWebSignature) :
    Subsingleton (Inhabited ((S = singleSignature) ⊕' (S = signature))) := by
  have h : singleSignature ≠ signature := fun h => by
    have : Subsingleton signature.Colour := h ▸ inferInstanceAs (Subsingleton Unit)
    exact Bool.false_ne_true (this.elim (α := Bool) false true)
  refine ⟨fun a b => ?_⟩
  rcases a with ⟨a | a⟩ <;> rcases b with ⟨b | b⟩
  · rfl
  · exact absurd (a.symm.trans b) h
  · exact absurd (b.symm.trans a) h
  · rfl

/-- Over `ℂ(q)` the spider has an interpretation. -/
theorem nonempty_spiderFunctor_generic :
    Nonempty (SpiderFunctor (genericParameter ℂ) singleSignature) :=
  ⟨interpretation _⟩

variable {K : Type} [Field K] {q : Kˣ} [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- A single strand has the module of highest weight the short fundamental weight, a double strand
that of highest weight the long one. -/
theorem hasHighestWeight_strandRep (q : Kˣ) [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] :
    RankTwoSanity.HasHighestWeight q CartanDatum.typeG2
        (FurtherNotions.G2Spider.strandRep q signature Strand.single) ![1, 0] ∧
      RankTwoSanity.HasHighestWeight q CartanDatum.typeG2
        (FurtherNotions.G2Spider.strandRep q signature Strand.double) ![0, 1] := by
  refine ⟨RankTwoSanity.hasHighestWeight_g2V q, ?_⟩
  obtain ⟨v, hv, h⟩ := FurtherNotions.G2Fundamental.Sanity.exists_highest_weight q
  refine ⟨v, hv, fun i => ⟨(h i).1, (h i).2.trans ?_⟩⟩
  congr 1
  fin_cases i <;> simp [CartanDatum.typeG2]

/-- Isomorphic representations have the same dimension. -/
theorem finrank_eq_of_iso {A : Type} [Ring A] [Algebra K A] {M N : Hopf.FDRep K A} (e : M ≅ N) :
    Module.finrank K M.V = Module.finrank K N.V :=
  LinearEquiv.finrank_eq
    { e.hom.1 with
      invFun := e.inv.1
      left_inv := fun x => DFunLike.congr_fun (congrArg Subtype.val e.hom_inv_id) x
      right_inv := fun x => DFunLike.congr_fun (congrArg Subtype.val e.inv_hom_id) x }

/-- On webs of both kinds of strands an interpretation is a functor on the G2 spider that gives a
single strand dimension `7` and a double strand dimension `14`. -/
theorem finrank_obj_both (Φ : SpiderFunctor q signature) :
    ∃ F : G2.Spider q ⥤ Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2)),
      FurtherTheory.G2Spider.toSpider q ⋙ F = Φ.functor ∧
        Module.finrank K (F.obj ⟨[Strand.single]⟩).V = 7 ∧
        Module.finrank K (F.obj ⟨[Strand.double]⟩).V = 14 :=
  ⟨FurtherNotions.G2Spider.onSpider Φ, FurtherNotions.G2Spider.toSpider_comp_onSpider Φ,
    (finrank_eq_of_iso (Φ.strandIso Strand.single)).trans (Module.finrank_fin_fun K),
    (finrank_eq_of_iso (Φ.strandIso Strand.double)).trans (Module.finrank_fin_fun K)⟩

/-- Over `ℂ(q)` there is an interpretation on webs of both kinds of strands. -/
theorem exists_finrank_both : ∃ Φ : SpiderFunctor (genericParameter ℂ) signature,
    Module.finrank (RatFunc ℂ) (Φ.functor.obj ⟨[Strand.single]⟩).V = 7 ∧
      Module.finrank (RatFunc ℂ) (Φ.functor.obj ⟨[Strand.double]⟩).V = 14 := by
  obtain ⟨a, b, k, h⟩ := FurtherTheory.G2Spider.exists_inverses (genericParameter ℂ) Fact.out
  let Φ := FurtherNotions.G2Spider.bothInterpretation h
  exact ⟨Φ, (finrank_eq_of_iso (Φ.strandIso Strand.single)).trans (Module.finrank_fin_fun _),
    (finrank_eq_of_iso (Φ.strandIso Strand.double)).trans (Module.finrank_fin_fun _)⟩

/-- Over `ℂ(q)` webs of both kinds of strands give all homomorphisms between tensor products of the
two fundamental modules, which are the values, and combinations of webs have one value exactly when
they are equal in the spider. -/
theorem equivalence_both (Φ : SpiderFunctor (genericParameter ℂ) signature) :
    ∃ F : G2.Spider (genericParameter ℂ) ⥤ Hopf.FDRep (RatFunc ℂ)
        (Uq (RatFunc ℂ) (genericParameter ℂ) (RootDatum.rootLattice CartanDatum.typeG2)),
      FurtherTheory.G2Spider.toSpider _ ⋙ F = Φ.functor ∧ F.Full ∧ F.Faithful ∧
        F.essImage =
          isTensorWord (FurtherNotions.G2Spider.strandRep (genericParameter ℂ) signature) :=
  ⟨FurtherNotions.G2Spider.onSpider Φ, FurtherNotions.G2Spider.toSpider_comp_onSpider Φ,
    FurtherNotions.G2Spider.full_faithful_essImage Φ⟩

/-- Every interpretation gives a face with one side and a double leg the value zero, and one with
two sides and two double legs `q + 2 + q⁻¹` times the value of a double strand. -/
theorem map_double_faces (Φ : SpiderFunctor q signature) :
    Φ.functor.map (PlanarWebCategory.ofWebClass (rel := relations q) (s := ⟨[]⟩)
        (t := ⟨[Strand.double]⟩) (Quot.mk _ ⟨_, faceLayers_isWeb [Strand.double]⟩)) = 0 ∧
      Φ.functor.map (PlanarWebCategory.ofWebClass (rel := relations q) (s := ⟨[]⟩)
          (t := ⟨[Strand.double, Strand.double]⟩)
          (Quot.mk _ ⟨_, faceLayers_isWeb [Strand.double, Strand.double]⟩)) =
        (power q 2 + 2 + power q (-2)) •
          Φ.functor.map (PlanarWebCategory.cup (relations q) Strand.double) := by
  have hc : signature.IsWeb [] [Strand.double, Strand.double] [([], .cup Strand.double, [])] := by
    repeat' constructor
  have h (w : List Strand) := FurtherNotions.G2Spider.ofSlices_slicesOf (v := q) (faceLayers_isWeb w)
  have hF := Φ.map_vertex_ne_zero (i := some 0)
  have e := Φ.strandIso Strand.double
  refine ⟨(congrArg Φ.functor.map (h _).symm).trans
      (FurtherNotions.G2Spider.map_doubleMonogon Φ.functor hF e),
    (congrArg Φ.functor.map (h _).symm).trans
      ((FurtherNotions.G2Spider.map_doubleBigon Φ.functor hF e).trans
        (congrArg (_ • ·) (congrArg Φ.functor.map
          ((FurtherNotions.G2Spider.ofSlices_slicesOf hc).trans ?_))))⟩
  exact Hom₂.mk_congr (by simp [layerProd, layer])

/-- **The free choices do not matter.**  Over `ℂ(q)` all interpretations on webs of both kinds of
strands are isomorphic functors, and so are all interpretations on webs of single strands. -/
theorem nonempty_iso :
    (∀ Φ Ψ : SpiderFunctor (genericParameter ℂ) signature, Nonempty (Φ.functor ≅ Ψ.functor)) ∧
      ∀ Φ Ψ : SpiderFunctor (genericParameter ℂ) singleSignature,
        Nonempty (Φ.functor ≅ Ψ.functor) :=
  ⟨Supplements.G2Spider.nonempty_iso, FurtherNotions.G2Spider.nonempty_iso⟩

/-- An interpretation on webs of both kinds of strands restricts to one on single strands. -/
theorem exists_restriction (Φ : SpiderFunctor q signature) :
    ∃ Ψ : SpiderFunctor q singleSignature,
      Ψ.functor = FurtherTheory.G2Spider.inclusion q ⋙ Φ.functor :=
  ⟨FurtherNotions.G2Spider.restrict Φ, rfl⟩

/-- Over `ℂ(q)` every interpretation on webs of single strands extends, up to isomorphism, to webs
of both kinds of strands. -/
theorem exists_extension (Ψ : SpiderFunctor (genericParameter ℂ) singleSignature) :
    ∃ (Φ : SpiderFunctor (genericParameter ℂ) signature)
      (F : G2.Spider (genericParameter ℂ) ⥤ Hopf.FDRep (RatFunc ℂ)
        (Uq (RatFunc ℂ) (genericParameter ℂ) (RootDatum.rootLattice CartanDatum.typeG2))),
      FurtherTheory.G2Spider.toSpider _ ⋙ F = Φ.functor ∧
        Nonempty (FurtherTheory.G2Spider.spiderInclusion _ ⋙ F ≅ Ψ.functor) := by
  obtain ⟨Φ, h⟩ := FurtherNotions.G2Spider.exists_restrict_iso Ψ
  exact ⟨Φ, _, FurtherNotions.G2Spider.toSpider_comp_onSpider Φ,
    FurtherNotions.G2Spider.spiderInclusion_comp_onSpider Φ ▸ h⟩

/-- Over `ℂ(q)` there is exactly one interpretation on webs of single strands, up to isomorphism of
functors. -/
theorem exists_forall_nonempty_iso : ∃ Φ : SpiderFunctor (genericParameter ℂ) singleSignature,
    ∀ Ψ : SpiderFunctor (genericParameter ℂ) singleSignature, Nonempty (Ψ.functor ≅ Φ.functor) :=
  ⟨interpretation _, fun Ψ => FurtherNotions.G2Spider.nonempty_iso Ψ _⟩

/-- A loop of a double strand has the value of the source. -/
theorem map_double_loop (Φ : SpiderFunctor q signature) :
    Φ.functor.map (PlanarWebCategory.cup (relations q) Strand.double) ≫
        Φ.functor.map (PlanarWebCategory.cap (relations q) Strand.double) =
      (power q 18 + power q 12 + power q 10 + power q 8 + power q 6 + power q 2 + 2 +
        power q (-2) + power q (-6) + power q (-8) + power q (-10) + power q (-12) +
        power q (-18)) • 𝟙 _ := by
  let v : K := power q 18 + power q 12 + power q 10 + power q 8 + power q 6 + power q 2 + 2 +
    power q (-2) + power q (-6) + power q (-8) + power q (-10) + power q (-12) + power q (-18)
  have hd : PlanarWebCategory.DiagEq (relations q) [] [] (layerProd K doubleLoopLayers) (v • 1) :=
    PlanarWebCategory.diagEq_of_rel Relation.doubleLoop (prod_mem_cells (by repeat' constructor))
      (Submodule.smul_mem _ _ (one_mem_cells () _))
  have h : PlanarWebCategory.cup (relations q) Strand.double ≫
      PlanarWebCategory.cap (relations q) Strand.double = v • 𝟙 (𝟙_ (PlanarWebCategory _ _)) :=
    (Hom₂.mk_congr (by simp [layerProd, doubleLoopLayers, layer])).trans hd.mk_eq
  refine (Φ.functor.map_comp _ _).symm.trans ((congrArg Φ.functor.map h).trans ?_)
  exact (Φ.functor.map_smul _ _).trans (congrArg (v • ·) (Φ.functor.map_id _))

/-- Exchanging the arguments of an invariant pairing of the seven-dimensional module is the action
of `K_{2ρ}`. -/
theorem pairing_swap_V (b : G2Fundamental.V q ⊗ G2Fundamental.V q ⟶ 𝟙_ _)
    (x y : (G2Fundamental.V q).V) : b.1 (x ⊗ₜ[K] y) =
      b.1 (y ⊗ₜ[K] (G2Fundamental.V q).ρ (Uq.K K q _ FurtherNotions.G2Fundamental.twoRho) x) := by
  have hK (c : Fin 2) (j : Fin 7) :
      (G2Fundamental.V q).ρ (Uq.K K q _ (Finsupp.single c 1)) (Pi.single j 1 : Fin 7 → K) =
        ((q ^ (CartanDatum.typeG2.d c * G2Fundamental.weight j c) : Kˣ) : K) •
          (Pi.single j 1 : Fin 7 → K) := by
    rw [RankTwoSanity.g2V_K_apply, FurtherNotions.G2Fundamental.weightTorus_single, zpow_mul,
      zpow_natCast]
  have h0 : ∀ i, G2Fundamental.weight 3 i = 0 := by decide
  refine FurtherNotions.G2Fundamental.pairing_swap (RankTwoSanity.eq_top_of_invariant_g2V q) b
    (v := (Pi.single 3 1 : Fin 7 → K)) (fun h => one_ne_zero
      ((Pi.single_eq_same (M := fun _ : Fin 7 => K) 3 1).symm.trans (congrFun h 3)))
    (fun i => (hK i 3).trans ?_) (fun y => ?_) x y
  · rw [h0, mul_zero, zpow_zero, Units.val_one, one_smul]
  · let B : (Fin 7 → K) →ₗ[K] (Fin 7 → K) →ₗ[K] K :=
      TensorProduct.curry (M := Fin 7 → K) (N := Fin 7 → K) b.1
    have key : B (Pi.single 3 1) = B.flip (Pi.single 3 1) := by
      refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
      by_cases hj : j = 3
      · rw [hj]
        rfl
      · have hw : ∀ j : Fin 7, j ≠ 3 →
            ∃ c, (CartanDatum.typeG2.d c * G2Fundamental.weight j c : ℤ) ≠ 0 := by
          decide
        obtain ⟨c, hc⟩ := hw j hj
        have h3 := hK c 3
        rw [h0, mul_zero] at h3
        exact (FurtherNotions.G2Fundamental.pairing_eq_zero b (by rwa [zero_add]) h3 (hK c j)).trans
          (FurtherNotions.G2Fundamental.pairing_eq_zero b (by rwa [add_zero]) (hK c j) h3).symm
    exact LinearMap.congr_fun key y

/-- **Strands are symmetrically self-dual**, as the source asks of strands without orientation: in
every interpretation, exchanging the arguments of the image of a cap is the action of `K_{2ρ}`, the
conjugation by which is the square of the antipode. -/
theorem map_cap_swap (Φ : SpiderFunctor q signature) (c : Strand) :
    let F : PlanarWebCategory signature (relations q) ⥤
        Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2)) := Φ.functor
    let _ : F.Monoidal := Φ.monoidal
    let X := PlanarWebCategory.ofColour (relations q) c
    let b : F.obj X ⊗ F.obj X ⟶ 𝟙_ _ := Functor.LaxMonoidal.μ F X X ≫
      F.map (PlanarWebCategory.cap (relations q) c) ≫ Functor.OplaxMonoidal.η F
    let g := Uq.K K q (RootDatum.rootLattice CartanDatum.typeG2) FurtherNotions.G2Fundamental.twoRho
    (∀ a, HopfAlgebra.antipode K (HopfAlgebra.antipode K a) = g * a * HopfAlgebra.antipode K g) ∧
      ∀ x y : (F.obj X).V, b.1 (x ⊗ₜ[K] y) = b.1 (y ⊗ₜ[K] (F.obj X).ρ g x) := by
  intro F _ X b g
  refine ⟨fun a => ?_, fun x y => ?_⟩
  · rw [Uq.hopfAntipode_K]
    exact Uq.antipode_antipode_eq_conj _ FurtherNotions.G2Fundamental.pairing_twoRho a
  let e : F.obj X ≅ FurtherNotions.G2Spider.strandRep q signature c := Φ.strandIso c
  have key : ∀ x y, ((e.inv ⊗ₘ e.inv) ≫ b).1 (x ⊗ₜ[K] y) = ((e.inv ⊗ₘ e.inv) ≫ b).1
      (y ⊗ₜ[K] (FurtherNotions.G2Spider.strandRep q signature c).ρ g x) := by
    cases c
    · exact pairing_swap_V _
    · exact FurtherNotions.G2Fundamental.pairing_swap_V₂ _
  have he (x : (F.obj X).V) : e.inv.1 (e.hom.1 x) = x :=
    DFunLike.congr_fun (congrArg Subtype.val e.hom_inv_id) x
  have hb (x y : (F.obj X).V) : ((e.inv ⊗ₘ e.inv) ≫ b).1 (e.hom.1 x ⊗ₜ[K] e.hom.1 y) =
      b.1 (x ⊗ₜ[K] y) := congrArg b.1 (congrArg₂ (fun x y => x ⊗ₜ[K] y) (he x) (he y))
  have hg : (FurtherNotions.G2Spider.strandRep q signature c).ρ g (e.hom.1 x) =
      e.hom.1 ((F.obj X).ρ g x) := (LinearMap.congr_fun (e.hom.2 g) x).symm
  exact (hb x y).symm.trans ((key _ _).trans (hg ▸ hb y _))

/-- The value of a single loop in the relations is the one that the module of the strand forces on
every pairing. -/
theorem coevaluation_evaluation_eq [ExactPairing (G2Fundamental.V q) (G2Fundamental.V q)] :
    η_ (G2Fundamental.V q) (G2Fundamental.V q) ≫ ε_ _ _ =
      (power q 10 + power q 8 + power q 2 + 1 + power q (-2) + power q (-8) + power q (-10)) •
        𝟙 _ := by
  refine FurtherNotions.G2Fundamental.coevaluation_evaluation_eq.trans (congrArg (· • 𝟙 _) ?_)
  simp only [Fin.sum_univ_succ, power]
  simp
  ring

/-- One strand gets dimension `7` and two strands `49`. -/
theorem finrank_obj (Φ : SpiderFunctor q singleSignature) :
    Module.finrank K (Φ.functor.obj ⟨strands 1⟩).V = 7 ∧
      Module.finrank K (Φ.functor.obj ⟨strands 2⟩).V = 49 := by
  refine ⟨(finrank_eq_of_iso (Φ.strandIso ())).trans (RankTwoSanity.finrank_g2V q), ?_⟩
  refine (finrank_eq_of_iso (PlanarWebCategory.wordIso Φ.functor Φ.strandIso (strands 2))).trans ?_
  change Module.finrank K (TensorProduct K (Fin 7 → K) (TensorProduct K (Fin 7 → K) K)) = 49
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, Module.finrank_self,
    Module.finrank_fin_fun]

/-- No interpretation sends the strand to the trivial module. -/
theorem isEmpty_trivial_iso (Φ : SpiderFunctor q singleSignature) :
    IsEmpty (Φ.functor.obj ⟨strands 1⟩ ≅ 𝟙_ _) :=
  ⟨fun e => by
    have h := ((finrank_obj Φ).1).symm.trans (finrank_eq_of_iso e)
    change 7 = Module.finrank K K at h
    rw [Module.finrank_self] at h
    omega⟩

/-- The cup does not go to zero. -/
theorem map_cup_ne_zero (Φ : SpiderFunctor q singleSignature) :
    Φ.functor.map (PlanarWebCategory.cup (singleRelations q) ()) ≠ 0 := by
  intro h
  let X : Spider q := PlanarWebCategory.ofColour (singleRelations q) ()
  have hcup : Φ.functor.map (PlanarWebCategory.cup (singleRelations q) () ▷ X) = 0 := by
    rw [Functor.Monoidal.map_whiskerRight, h]
    simp
  have hzero : (𝟙 (Φ.functor.obj X)) = 0 := by
    have key : 𝟙 X = (λ_ X).inv ≫ PlanarWebCategory.cup (singleRelations q) () ▷ X ≫
        PlanarWebCategory.homMk (s := (X ⊗ X) ⊗ X) (t := X)
          (layer K [()] (.cap (singleSignature.dual ())) [])
          (PlanarWebCategory.layer_mem_webSpan rfl rfl) := by
      symm
      refine Eq.trans ?_ (PlanarWebCategory.diagEq_zigzagLeft (singleRelations q) ()).mk_eq
      rw [show (λ_ X).inv = eqToHom (congrArg PlanarWebCategory.mk (List.nil_append X.word)).symm
        from rfl, PlanarWebCategory.eqToHom_eq_homMk]
      exact Hom₂.mk_congr (by simp [layer, whisk_ι, X, PlanarWebCategory.ofColour])
    rw [← Φ.functor.map_id, key, Functor.map_comp, Functor.map_comp, hcup]
    simp
  have : Subsingleton (Φ.functor.obj X).V :=
    subsingleton_of_forall_eq 0 fun x => DFunLike.congr_fun (congrArg Subtype.val hzero) x
  have h0 : Module.finrank K (Φ.functor.obj X).V = 0 := Module.finrank_zero_of_subsingleton
  exact absurd (h0.symm.trans (finrank_obj Φ).1) (by norm_num)

/-- The invariant of the empty web is the identity of the trivial module. -/
theorem invariant_empty (Φ : SpiderFunctor q singleSignature) :
    Φ.invariant (s := strands 0) (Quot.mk _ ⟨[], by constructor⟩) = 𝟙 _ := by
  have h : PlanarWebCategory.ofWebClass (rel := singleRelations q) (s := 𝟙_ (Spider q))
      (t := ⟨strands 0⟩) (Quot.mk _ ⟨([] : List singleSignature.Layer), by constructor⟩) =
      𝟙 (⟨[]⟩ : Spider q) := Hom₂.mk_congr (by simp [layerProd])
  unfold SpiderFunctor.invariant
  erw [h, CategoryTheory.Functor.map_id, Category.id_comp]
  exact (Functor.Monoidal.εIso Φ.functor).hom_inv_id

/-- No vertex has the invariant zero. -/
theorem invariant_vertex_ne_zero {S : PlanarWebSignature}
    [Inhabited ((S = singleSignature) ⊕' (S = signature))] (Φ : SpiderFunctor q S) (i : S.Vertex)
    {s : List S.Colour} (hs : S.IsWeb [] s [([], .vertex i, [])]) :
    Φ.invariant (Quot.mk _ ⟨_, hs⟩) ≠ 0 := by
  intro h
  refine Φ.map_vertex_ne_zero (i := i) ?_
  obtain rfl : s = S.legs i := hs.2.2.2.symm.trans (List.append_nil _)
  unfold SpiderFunctor.invariant at h
  rw [PlanarWebCategory.vertex, PlanarWebCategory.eqToHom_eq_homMk]
  have h' := congrArg (fun f => inv (Functor.LaxMonoidal.ε Φ.functor) ≫ f ≫
    inv (PlanarWebCategory.wordIso Φ.functor Φ.strandIso (S.legs i)).hom) h
  simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id, IsIso.inv_hom_id_assoc,
    Limits.zero_comp, Limits.comp_zero] at h'
  refine Eq.trans (congrArg Φ.functor.map ?_) h'
  exact Hom₂.mk_congr (by simp [layerProd, layer])

/-- The vertex on two single strands and a double one has a non-zero invariant in `V ⊗ V ⊗ V₂`. -/
theorem invariant_mixed_vertex_ne_zero (Φ : SpiderFunctor q signature) :
    tensorWord (FurtherNotions.G2Spider.strandRep q signature)
        [Strand.single, Strand.single, Strand.double] =
      G2Fundamental.V q ⊗ G2Fundamental.V q ⊗ FurtherNotions.G2Fundamental.V₂ q ⊗ 𝟙_ _ ∧
      Φ.invariant (s := [Strand.single, Strand.single, Strand.double])
        (Quot.mk _ ⟨[([], .vertex (some 0), [])], by repeat' constructor⟩) ≠ 0 :=
  ⟨rfl, invariant_vertex_ne_zero Φ _ _⟩

/-- The invariant of a cup, paired by the value of a cap, is the value of a loop. -/
theorem invariant_cup_pairing (Φ : SpiderFunctor q singleSignature) :
    Φ.invariant (s := strands 2) (Quot.mk _ ⟨[([], .cup (), [])], by repeat' constructor⟩) ≫
        (PlanarWebCategory.wordIso Φ.functor Φ.strandIso (strands 2)).inv ≫
          Φ.functor.map (PlanarWebCategory.homMk (rel := singleRelations q) (s := ⟨strands 2⟩)
            (t := 𝟙_ (Spider q)) (layerProd K [([], .cap (), [])])
            (prod_mem_cells (by repeat' constructor))) ≫
          Functor.OplaxMonoidal.η Φ.functor =
      (power q 10 + power q 8 + power q 2 + 1 + power q (-2) + power q (-8) + power q (-10)) •
        𝟙 _ := by
  let v : K :=
    power q 10 + power q 8 + power q 2 + 1 + power q (-2) + power q (-8) + power q (-10)
  have hd : PlanarWebCategory.DiagEq (singleRelations q) [] []
      (layerProd K loopLayers) (v • 1) :=
    PlanarWebCategory.diagEq_of_rel Relation.loop (prod_mem_cells loopLayers_isWeb)
      (Submodule.smul_mem _ _ (one_mem_cells () _))
  have h : PlanarWebCategory.ofWebClass (rel := singleRelations q) (s := 𝟙_ (Spider q))
      (t := ⟨strands 2⟩) (Quot.mk _ ⟨[([], .cup (), [])], by repeat' constructor⟩) ≫
        PlanarWebCategory.homMk (rel := singleRelations q) (s := ⟨strands 2⟩) (t := 𝟙_ (Spider q))
          (layerProd K [([], .cap (), [])]) (prod_mem_cells (by repeat' constructor)) =
      v • 𝟙 (𝟙_ (Spider q)) := by
    refine Eq.trans ?_ hd.mk_eq
    exact Hom₂.mk_congr (by simp [layerProd, loopLayers, between])
  unfold SpiderFunctor.invariant
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc]
  erw [h, Functor.map_smul, CategoryTheory.Functor.map_id]
  simp [v]

/-- The invariant of a cup of a double strand, paired by the value of a cap, is the value of a loop
of a double strand. -/
theorem invariant_double_cup_pairing (Φ : SpiderFunctor q signature) :
    Φ.invariant (s := [Strand.double, Strand.double])
        (Quot.mk _ ⟨[([], .cup Strand.double, [])], by repeat' constructor⟩) ≫
        (PlanarWebCategory.wordIso Φ.functor Φ.strandIso [Strand.double, Strand.double]).inv ≫
          Φ.functor.map (PlanarWebCategory.cap (relations q) Strand.double) ≫
          Functor.OplaxMonoidal.η Φ.functor =
      (power q 18 + power q 12 + power q 10 + power q 8 + power q 6 + power q 2 + 2 +
        power q (-2) + power q (-6) + power q (-8) + power q (-10) + power q (-12) +
        power q (-18)) • 𝟙 _ := by
  have h : PlanarWebCategory.ofWebClass (rel := relations q) (s := 𝟙_ (PlanarWebCategory _ _))
      (t := ⟨[Strand.double, Strand.double]⟩)
      (Quot.mk _ ⟨[([], .cup Strand.double, [])], by repeat' constructor⟩) =
      PlanarWebCategory.cup (relations q) Strand.double :=
    Hom₂.mk_congr (by simp [layerProd, layer])
  unfold SpiderFunctor.invariant
  erw [h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  erw [reassoc_of% map_double_loop Φ]
  simp

/-- The second half of a bigon: a strand and two of three legs end on a vertex, whose third leg
remains. -/
def bigonEnd (q : Kˣ) : (⟨strands 1⟩ : Spider q) ⊗ ⟨strands 3⟩ ⟶ ⟨strands 1⟩ :=
  PlanarWebCategory.homMk
    (layerProd K [between 0 (.cap ()) 2, between 2 (.vertex ()) 0, between 1 (.cap ()) 2,
      between 0 (.cap ()) 1])
    (prod_mem_cells (by repeat' constructor))

/-- The invariant of a vertex, contracted with the value of a second vertex on two legs, is the
value of a bigon. -/
theorem invariant_vertex_bigon (Φ : SpiderFunctor q singleSignature) :
    let X : Spider q := ⟨strands 1⟩
    (ρ_ (Φ.functor.obj X)).inv ≫
        Φ.functor.obj X ◁
          (Φ.invariant (s := strands 3)
              (Quot.mk _ ⟨[([], .vertex (), [])], by repeat' constructor⟩) ≫
            (PlanarWebCategory.wordIso Φ.functor Φ.strandIso (strands 3)).inv) ≫
          Functor.LaxMonoidal.μ Φ.functor X ⟨strands 3⟩ ≫ Φ.functor.map (bigonEnd q) =
      (-(power q 6 + power q 4 + power q 2 + power q (-2) + power q (-4) + power q (-6))) •
        𝟙 _ := by
  let X : Spider q := ⟨strands 1⟩
  let six : K := power q 6 + power q 4 + power q 2 + power q (-2) + power q (-4) + power q (-6)
  let W := PlanarWebCategory.ofWebClass (rel := singleRelations q) (s := 𝟙_ (Spider q))
    (t := ⟨strands 3⟩) (Quot.mk _ ⟨[([], .vertex (), [])], by repeat' constructor⟩)
  have hd : PlanarWebCategory.DiagEq (singleRelations q) (strands 1) (strands 1)
      (layerProd K bigonLayers) ((-six) • 1) := by
    refine PlanarWebCategory.diagEq_of_rel ?_ (prod_mem_cells bigonLayers_isWeb)
      (Submodule.smul_mem _ _ (one_mem_cells_of_eq () rfl))
    rw [neg_smul, sub_neg_eq_add]
    exact Relation.bigon
  have key : (ρ_ X).inv ≫ X ◁ W ≫ bigonEnd q = (-six) • 𝟙 X := by
    refine Eq.trans ?_ hd.mk_eq
    rw [show (ρ_ X).inv = eqToHom (congrArg PlanarWebCategory.mk (List.append_nil X.word)).symm
      from rfl, PlanarWebCategory.eqToHom_eq_homMk]
    exact Hom₂.mk_congr (by simp [bigonLayers, between, layerProd, whisk_ι, X])
  have h := congrArg Φ.functor.map key
  rw [Functor.map_comp, Functor.map_comp, Functor.map_smul, CategoryTheory.Functor.map_id,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_rightUnitor_inv] at h
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc] at h
  refine Eq.trans ?_ h
  unfold SpiderFunctor.invariant
  erw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rfl

/-- The invariant of a vertex, contracted with the value of a second vertex on two legs. -/
def bigonValue (Φ : SpiderFunctor q singleSignature) :
    Φ.functor.obj ⟨strands 1⟩ ⟶ Φ.functor.obj ⟨strands 1⟩ :=
  (ρ_ (Φ.functor.obj ⟨strands 1⟩)).inv ≫
    Φ.functor.obj ⟨strands 1⟩ ◁
      (Φ.invariant (s := strands 3)
          (Quot.mk _ ⟨[([], .vertex (), [])], by repeat' constructor⟩) ≫
        (PlanarWebCategory.wordIso Φ.functor Φ.strandIso (strands 3)).inv) ≫
      Functor.LaxMonoidal.μ Φ.functor ⟨strands 1⟩ ⟨strands 3⟩ ≫ Φ.functor.map (bigonEnd q)

/-- The number in front of the strand is that of the bigon relation. -/
theorem bigonValue_eq (Φ : SpiderFunctor q singleSignature) : bigonValue Φ =
    (-(power q 6 + power q 4 + power q 2 + power q (-2) + power q (-4) + power q (-6))) •
      𝟙 _ :=
  invariant_vertex_bigon Φ

/-- Over `ℂ(q)` an interpretation gives one strand a module of dimension seven with a vector of
the short fundamental weight. -/
theorem exists_weight_strand :
    ∃ Φ : SpiderFunctor (genericParameter ℂ) singleSignature,
      Module.finrank (RatFunc ℂ) (Φ.functor.obj ⟨strands 1⟩).V = 7 ∧
        ∃ v : (Φ.functor.obj ⟨strands 1⟩).V, v ≠ 0 ∧
          (Φ.functor.obj ⟨strands 1⟩).ρ (Uq.K _ _ _ (Finsupp.single 0 1)) v =
            (genericParameter ℂ : RatFunc ℂ) • v := by
  refine ⟨interpretation _, (finrank_obj _).1, ?_⟩
  obtain ⟨v, hv, h⟩ := RankTwoSanity.hasHighestWeight_g2V (genericParameter ℂ)
  let e : (interpretation (genericParameter ℂ)).functor.obj (PlanarWebCategory.ofColour _ ()) ≅
    G2Fundamental.V (genericParameter ℂ) := (interpretation (genericParameter ℂ)).strandIso ()
  refine ⟨e.inv.1 v, fun h0 => hv ?_, ?_⟩
  · exact (DFunLike.congr_fun (congrArg Subtype.val e.inv_hom_id) v).symm.trans
      ((congrArg e.hom.1 h0).trans (map_zero e.hom.1))
  · refine (LinearMap.congr_fun (e.inv.2 _) v).symm.trans ?_
    change e.inv.1 _ = _
    rw [(h 0).2, map_smul]
    simp [CartanDatum.typeG2]
    rfl

/-- Over `ℂ(q)` the spider has an interpretation, and it gives the vertex a non-zero invariant. -/
theorem exists_invariant_vertex_ne_zero :
    ∃ Φ : SpiderFunctor (genericParameter ℂ) singleSignature,
      Φ.invariant (s := strands 3)
        (Quot.mk _ ⟨[([], .vertex (), [])], by repeat' constructor⟩) ≠ 0 :=
  ⟨interpretation _, invariant_vertex_ne_zero _ _ _⟩

/-- Over `ℂ(q)` an interpretation gives the contracted invariant of a vertex the value of a
bigon. -/
theorem exists_invariant_vertex_bigon :
    ∃ Φ : SpiderFunctor (genericParameter ℂ) singleSignature,
      let X : Spider (genericParameter ℂ) := ⟨strands 1⟩
      (ρ_ (Φ.functor.obj X)).inv ≫
          Φ.functor.obj X ◁
            (Φ.invariant (s := strands 3)
                (Quot.mk _ ⟨[([], .vertex (), [])], by repeat' constructor⟩) ≫
              (PlanarWebCategory.wordIso Φ.functor Φ.strandIso (strands 3)).inv) ≫
            Functor.LaxMonoidal.μ Φ.functor X ⟨strands 3⟩ ≫
              Φ.functor.map (bigonEnd (genericParameter ℂ)) =
        (-(power (genericParameter ℂ) 6 + power (genericParameter ℂ) 4 +
            power (genericParameter ℂ) 2 + power (genericParameter ℂ) (-2) +
            power (genericParameter ℂ) (-4) + power (genericParameter ℂ) (-6))) • 𝟙 _ :=
  ⟨interpretation _, invariant_vertex_bigon _⟩

end

end Skein.G2.FunctorSanity
