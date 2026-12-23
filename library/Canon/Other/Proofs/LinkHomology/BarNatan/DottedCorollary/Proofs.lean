import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MovieExistence
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DiscComplex
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DottedBracketHom
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.GradedMovieMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.TheoremFour
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MovieChains
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SkeinClass.Euler
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.StepHomotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TangleMaps.Canopoly
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Tautological
import Canon.Other.Proofs.Lemmas.LinkHomology.TotalHomology
import Canon.Other.Proofs.Knot.Tangle.Projection
import Canon.Other.Proofs.Knot.Tangle.TangleAlgebraHom
import Canon.Other.Proofs.LinkHomology.BarNatan.Discs
import Canon.Other.Proofs.LinkHomology.BarNatan.DiscComplex
import Canon.Other.Proofs.LinkHomology.BarNatan.DottedFunctoriality.GradedForm
import Canon.Other.Proofs.LinkHomology.BarNatan.KhovanovTQFT
import Canon.Other.Proofs.LinkHomology.BarNatan.SkeinClass
import Canon.Other.Proofs.LinkHomology.BarNatan.TangleCanopoly
import Canon.Other.Proofs.LinkHomology.BarNatan.TautologicalFunctor
import Canon.Other.Proofs.LinkHomology.Khovanov.Homology
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Khovanov homology from dotted cobordisms

The relations and the grading, planar algebras with invariance, movies, cobordisms of tangle
diagrams, discs and the Khovanov complex.
-/

namespace Canon.BarNatan

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram

universe u

variable {k : Type u} [CommRing k] {D : LinkDiagram}

lemma khovanovDifferential_mem (hD : D.IsPlanar) (i : ℤ) (v : ↥(⨆ j, khovanovChains k D i j)) :
    khovanovDifferential k D v.1 ∈ ⨆ j, khovanovChains k D (i + 1) j :=
  (Submodule.map_iSup _ _).trans_le (iSup_mono fun j => map_khovanovChains_le k hD i j)
    (Submodule.mem_map_of_mem v.2)

/-- The chains of degree `i` as families of morphisms out of the empty smoothing. -/
noncomputable def chainDiscEquiv {D : LinkDiagram}
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar) (i : ℤ) :
    ↥(⨆ j, khovanovChains k D i j) ≃ₗ[k]
      ∀ B : (VirtualTangleDiagram.ofLinkDiagram D).Layer i,
        (LocalCob.mk Smoothing.empty : DottedCob k 0) ⟶ ⟨stateSmoothing hD B.1⟩ :=
  LinearEquiv.ofBijective ((chainDiscs k hD i).domRestrict _)
    ⟨fun v w h => Subtype.ext ((chainDiscs_bijOn i).2.1 v.2 w.2 h), fun x =>
      let ⟨v, hv, hx⟩ := (chainDiscs_bijOn i).2.2 (Set.mem_univ x)
      ⟨⟨v, hv⟩, hx⟩⟩

lemma discComplex_d (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar) (i : ℤ)
    (v : ↥(⨆ j, khovanovChains k D i j)) :
    ((tautologicalComplexFunctor k).obj ((toDottedComplex k 0).obj
        ((VirtualTangleDiagram.ofLinkDiagram D).bracket k hD))).d
        i (i + 1) (chainDiscEquiv hD i v) =
      chainDiscEquiv hD (i + 1)
        ⟨_, khovanovDifferential_mem (isPlanar_of_ofLinkDiagram hD) i v⟩ :=
  tautologicalComplex_d_chainDiscs i v.1

lemma exists_discComplex_homology (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar) (i : ℤ) :
    let C := (tautologicalComplexFunctor k).obj
      ((toDottedComplex k 0).obj
        ((VirtualTangleDiagram.ofLinkDiagram D).bracket k hD))
    ∃ E : DirectSum ℤ (khovanovHomology k D i) ≃ₗ[k] C.homology i,
      ∀ (j : ℤ) (z : khovanovCycles k D i j), ∃ c : C.cycles i,
        C.iCycles i c = chainDiscs k hD i z.1 ∧
          E (DirectSum.of (khovanovHomology k D i) j (Submodule.Quotient.mk z)) =
            C.homologyπ i c := by
  intro C
  have hP := isPlanar_of_ofLinkDiagram hD
  obtain ⟨e, he⟩ := exists_totalHomology_equiv (R := k) hP i
  let S := C.sc' (i - 1) i (i + 1)
  let φ := chainDiscEquiv (k := k) hD i
  let φ' : ↥(⨆ j, khovanovChains k D i j) →ₗ[k] S.X₂ := φ.toLinearMap
  have hA : ∀ i, totalChains k D i = ⨆ j, khovanovChains k D i j := totalChains_eq_iSup
  let T : totalCycles k D i →ₗ[k] LinearMap.ker S.g.hom :=
    (φ'.comp (Submodule.inclusion (inf_le_left.trans (hA i).le))).codRestrict _
      fun v => by
        refine LinearMap.mem_ker.2 ?_
        refine (discComplex_d hD i _).trans ?_
        exact (congrArg _ (Subtype.ext (LinearMap.mem_ker.1 v.2.2))).trans (map_zero _)
  have hT : Function.Bijective T := by
    refine ⟨fun v w h => Subtype.ext (congrArg (fun x : ↥(⨆ j, khovanovChains k D i j) => x.1)
      (φ.injective (congrArg Subtype.val h :))), fun x => ?_⟩
    obtain ⟨w, hw⟩ := φ.surjective x.1
    have hx : S.g.hom x.1 = 0 := x.2
    rw [← hw] at hx
    have h0 := (chainDiscEquiv (k := k) hD (i + 1)).map_eq_zero_iff.1
      ((discComplex_d hD i w).symm.trans hx)
    exact ⟨⟨w.1, (hA i).ge w.2, LinearMap.mem_ker.2 (congrArg Subtype.val h0)⟩, Subtype.ext hw⟩
  have hrange : ((totalBoundaries k D i).comap (totalCycles k D i).subtype).map T =
      LinearMap.range S.moduleCatToCycles := by
    have hstep : ∀ a (ha : a ∈ ⨆ j, khovanovChains k D (i - 1) j),
        S.f.hom (chainDiscEquiv (k := k) hD (i - 1) ⟨a, ha⟩) =
          φ ⟨khovanovDifferential k D a, by
            simpa using khovanovDifferential_mem hP (i - 1) ⟨a, ha⟩⟩ := by
      intro a ha
      have key : ∀ (l : ℤ) (hl : i - 1 + 1 = l)
          (hm : khovanovDifferential k D a ∈ ⨆ j, khovanovChains k D l j),
          C.d (i - 1) l (chainDiscEquiv (k := k) hD (i - 1) ⟨a, ha⟩) =
            chainDiscEquiv (k := k) hD l ⟨_, hm⟩ := by
        rintro l rfl hm
        exact discComplex_d hD (i - 1) ⟨a, ha⟩
      exact key i (sub_add_cancel i 1) _
    ext x
    constructor
    · rintro ⟨v, ⟨a, ha, hav⟩, rfl⟩
      refine ⟨chainDiscEquiv (k := k) hD (i - 1) ⟨a, (hA _).le ha⟩, Subtype.ext ?_⟩
      exact (hstep a _).trans (congrArg φ (Subtype.ext hav))
    · rintro ⟨w, rfl⟩
      obtain ⟨a, rfl⟩ := (chainDiscEquiv (k := k) hD (i - 1)).surjective w
      refine ⟨⟨khovanovDifferential k D a.1, ?_, ?_⟩, ⟨a.1, (hA _).ge a.2, rfl⟩, Subtype.ext ?_⟩
      · simpa [hA] using khovanovDifferential_mem hP (i - 1) a
      · exact LinearMap.mem_ker.2 (congr($(bracketDifferential_comp_self (0 : k) 0 hP) a.1))
      · exact (hstep a.1 a.2).symm
  let Φ := (Submodule.Quotient.equiv _ _ (LinearEquiv.ofBijective T hT) hrange).symm.trans e
  let h₀ := C.homologyIsoSc' (i - 1) i (i + 1) (CochainComplex.prev ℤ i) (CochainComplex.next ℤ i)
  refine ⟨((h₀.trans S.moduleCatHomologyIso).toLinearEquiv.trans Φ).symm, fun j z => ?_⟩
  have hz : z.1 ∈ totalCycles k D i := ⟨khovanovChains_le_totalChains i j z.2.1, z.2.2⟩
  let K := S.moduleCatCyclesIso.inv (T ⟨z.1, hz⟩)
  let c := (C.cyclesIsoSc' (i - 1) i (i + 1) (CochainComplex.prev ℤ i)
    (CochainComplex.next ℤ i)).inv K
  refine ⟨c, ?_, (LinearEquiv.symm_apply_eq _).2 ?_⟩
  · show C.iCycles i c = φ ⟨z.1, (hA i).le hz.1⟩
    exact (congr($(C.cyclesIsoSc'_inv_iCycles (i - 1) i (i + 1) (CochainComplex.prev ℤ i)
      (CochainComplex.next ℤ i)) K)).trans
        (congr($(S.moduleCatCyclesIso_inv_iCycles) (T ⟨z.1, hz⟩)))
  · rw [← he j z hz]
    show _ = Φ (S.moduleCatHomologyIso.hom (h₀.hom (C.homologyπ i c)))
    have h1 : h₀.hom (C.homologyπ i c) = S.homologyπ K := by
      refine (congr($(C.π_homologyIsoSc'_hom (i - 1) i (i + 1) (CochainComplex.prev ℤ i)
        (CochainComplex.next ℤ i)) c)).trans (congrArg (fun x => S.homologyπ x) ?_)
      exact Iso.inv_hom_id_apply (C.cyclesIsoSc' (i - 1) i (i + 1) (CochainComplex.prev ℤ i)
        (CochainComplex.next ℤ i)) K
    have h2 : S.moduleCatHomologyIso.hom (S.homologyπ K) =
        Submodule.Quotient.mk (T ⟨z.1, hz⟩) := by
      refine (congr($(S.π_moduleCatCyclesIso_hom) K)).trans ?_
      exact congrArg (fun x => S.moduleCatLeftHomologyData.π x)
        (Iso.inv_hom_id_apply S.moduleCatCyclesIso (T ⟨z.1, hz⟩))
    rw [h1, h2]
    refine congrArg e ((LinearEquiv.eq_symm_apply _).2 ?_)
    rfl

/-- Parts (1) and (2) of `dottedCob_khovanovHomology` on diagrams: spanning by discs, the
tautological functor and the Khovanov complex.

Route: the spanning by discs is the reduction by the local relations indicated in §11.2
(`discSpan_eq_top`); the isomorphism with the TQFT uses in addition that the TQFT respects the
relations and separates the disc cobordisms (`dottedHomMap_injective`, `discMap_naturality`); the
bracket goes to the Khovanov complex edge by edge (`tautologicalComplex_d_chainDiscs`), and its
homology splits by quantum degree (`exists_totalHomology_equiv`). Departures: cobordisms are
abstract surfaces as §11.3 allows, and the relations are used as printed, not derived from `S`, `T`
and `4Tu`. -/
theorem dottedCob_discs_and_khovanovComplex (k : Type u) [CommRing k] :
    (∀ (n : ℕ) (S T : DottedCob k n), (Submodule.span k
      (DottedCob.ofCobordism '' Set.ofPred Cobordism.IsDottedDiscs) :
        Submodule k (S ⟶ T)) = ⊤) ∧
    (∃ e : khovanovTQFT k ≅ LocalCob.tautologicalFunctor (LocalCob.mk Smoothing.empty),
      ∀ T : DottedCob k 0, (e.hom.app T).hom = discMap k T) ∧
    ∀ (D : LinkDiagram) (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar),
      let C := (tautologicalComplexFunctor k).obj
        ((toDottedComplex k 0).obj
        ((VirtualTangleDiagram.ofLinkDiagram D).bracket k hD))
      ∀ i : ℤ,
        Set.BijOn (chainDiscs k hD i) ↑(⨆ j, khovanovChains k D i j) Set.univ ∧
        (∀ j, ∀ v ∈ khovanovChains k D i j, ∀ B, chainDiscs k hD i v B ∈
          DottedCob.homogeneous k (j - (i + D.writhe)) _ _) ∧
        C.d i (i + 1) ∘ chainDiscs k hD i =
          chainDiscs k hD (i + 1) ∘ khovanovDifferential k D ∧
        ∃ h : DirectSum ℤ (khovanovHomology k D i) ≃ₗ[k] C.homology i,
          ∀ (j : ℤ) (z : khovanovCycles k D i j), ∃ c : C.cycles i,
            C.iCycles i c = chainDiscs k hD i z.1 ∧
              h (DirectSum.of (khovanovHomology k D i) j (Submodule.Quotient.mk z)) =
                C.homologyπ i c := by
  refine ⟨fun n S T => eq_top_iff.2 fun φ _ => ?_, ⟨khovanovTQFTIso k,
    fun _ => LinearMap.ext fun _ => rfl⟩, fun D hD i =>
    ⟨chainDiscs_bijOn i, fun _ _ hv B => chainDiscs_mem_homogeneous hv B,
      funext (tautologicalComplex_d_chainDiscs i),
      exists_discComplex_homology hD i⟩⟩
  have h : φ ∈ discSpan k S.smoothing T.smoothing := discSpan_eq_top (k := k) ▸ Submodule.mem_top
  rw [show (DottedCob.ofCobordism '' Set.ofPred Cobordism.IsDottedDiscs) =
      {ψ : S ⟶ T | ∃ h, h.IsDottedDiscs ∧ ψ = DottedCob.ofCobordism h} from
    Set.ext fun ψ => ⟨fun ⟨c, hc, e⟩ => ⟨c, hc, e.symm⟩, fun ⟨c, hc, e⟩ => ⟨c, hc, e.symm⟩⟩]
  exact h

open VirtualTangleDiagram in
/-- The tautological functor carries the maps of a movie to Khovanov's maps on homology up to
sign.

Route: a formal map over `k` is homotopic to one from `ℤ`
(`Movie.nonempty_homotopy_changeRingHom`); that one acts on discs as its map of chains
(`tautologicalComplexFunctor_map_chainDiscs`), which agrees on cycles with Khovanov's up to sign
and boundaries (`Movie.exists_sign_formalMovieMap`). -/
theorem dottedCob_movieMaps_khovanov (k : Type u) [CommRing k] (X Y : DrawnDiagram)
    (T : LinkCobordism X.link Y.link) (J : X.MovieBetween Y T) (φ : _) (χ : _)
    (hφ : J.IsFormalMovieMap k X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram φ)
    (hχ : J.IsMovieMap k χ) : InducesUpToSign k φ χ := by
  obtain ⟨φ₀, hφ₀, -⟩ := Movie.exists_isFormalMovieMap_isHomogeneousMap
    (fun _ _ hD hD' s => s.exists_isFormalStepMap_isHomogeneousMap ℤ hD hD') J
    X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram
  obtain ⟨H⟩ := Movie.nonempty_homotopy_changeRingHom (Int.castRingHom k)
    (fun _ _ _ _ _ _ _ h h' => h.nonempty_homotopy h') hφ₀ hφ
  obtain ⟨ε, hε, hcyc⟩ := Movie.exists_sign_formalMovieMap (R := k) hφ₀ hχ
  refine ⟨ε, hε, fun z hz => ?_⟩
  obtain ⟨u, hu⟩ := exists_boundary_of_homotopy H.symm hz
  obtain ⟨w, hw⟩ := hcyc z hz
  refine ⟨w + u, fun i => ?_⟩
  rw [sub_eq_iff_eq_add'.1 (hu i), tautologicalComplexFunctor_map_chainDiscs,
    map_add (khovanovDifferential k Y.diagram), hw]
  exact (map_add (chainDiscs k _ i) _ _).symm.trans
    (congrArg (chainDiscs k _ i) (by abel))

/-- Part (0) of `dottedCob_khovanovHomology`: S, T and 4Tu hold, the functor to dotted cobordisms is
linear and keeps the smoothing, and the category is graded by the degree.

Route: §11.2 derives S, T and 4Tu from the four relations; here that is `localRelations_follow`,
by the faithful TQFT, and gluing carries it to every cobordism (`glueLocal_mem_of_mem`). -/
theorem dottedCob_relations_and_grading (k : Type u) [CommRing k] :
    HoldsInDottedCob (localRelations k) ∧
      (∀ n : ℕ, (UndottedCob.toDotted k n).Linear k ∧
        ∀ S : UndottedCob k n, ((UndottedCob.toDotted k n).obj S).smoothing = S.smoothing) ∧
      ∀ (n : ℕ) (S T : DottedCob k n),
        DirectSum.IsInternal fun d : ℤ => DottedCob.homogeneous k d S T :=
  ⟨fun _ hr _ _ _ X => glueLocal_mem_of_mem (localRelations_follow hr) X,
    fun _ => ⟨inferInstance, fun _ => rfl⟩, fun _ S T => DottedCob.isInternal_homogeneous S T⟩

open VirtualTangleDiagram in
/-- Exactly one functor has as its value at the class of a cobordism the one dotted map of each of
its movies. -/
theorem existsUnique_dottedKh_functor_iff (k : Type u) [CommRing k]
    (hstep : ∀ (D D' : LinkDiagram) (hD : (ofLinkDiagram D).IsPlanar)
      (hD' : (ofLinkDiagram D').IsPlanar) (s : MovieStep D D') (φ φ' : _),
      s.IsFormalStepMap k hD hD' φ → s.IsFormalStepMap k hD hD' φ' → Nonempty (Homotopy φ φ'))
    (hmap : ∀ (X Y : DrawnDiagram) (hX : (ofLinkDiagram X.diagram).IsPlanar)
      (hY : (ofLinkDiagram Y.diagram).IsPlanar) (T : LinkCobordism X.link Y.link)
      (J : Movie T 0 X.drawing 1 Y.drawing), ∃ φ, J.IsFormalMovieMap ℤ hX hY φ)
    (hiso : ∀ (X Y : DrawnDiagram) (hX : (ofLinkDiagram X.diagram).IsPlanar)
      (hY : (ofLinkDiagram Y.diagram).IsPlanar) (T T' : LinkCobordism X.link Y.link),
      T.IsIsotopicRelBoundary T' →
        ∀ (J : Movie T 0 X.drawing 1 Y.drawing) (J' : Movie T' 0 X.drawing 1 Y.drawing) (φ φ' : _),
          J.IsFormalMovieMap ℤ hX hY φ → J'.IsFormalMovieMap ℤ hX hY φ' →
            (toKobUpToSign ℤ).map φ = (toKobUpToSign ℤ).map φ') :
    ∃! G : ∀ X Y : DrawnDiagram, (X ⟶ Y) → (X.dottedBracket k ⟶ Y.dottedBracket k),
      (∀ X, G X X (𝟙 X) = 𝟙 _) ∧
      (∀ X Y Z (f : X ⟶ Y) (g : Y ⟶ Z), G X Z (f ≫ g) = G X Y f ≫ G Y Z g) ∧
      ∀ (X Y : DrawnDiagram) (S : CollaredCobordism X.link Y.link) (T : _),
        S.toLinkCobordism.IsIsotopicRelBoundary T →
        ∀ (J : X.MovieBetween Y T) g, DrawnDiagram.IsDottedMovieMap k J g ↔ g = G X Y S.toHom := by
  obtain ⟨G, ⟨hid, hcomp, hG⟩, huniq⟩ := existsUnique_dottedKh_functor k hstep hmap hiso
  refine ⟨G, ⟨hid, hcomp, fun X Y S T hT J g => ⟨fun hg => ?_, fun e => e ▸ hG X Y S T hT J⟩⟩,
    fun G' hG' => huniq G' ⟨hG'.1, hG'.2.1, fun X Y S T hT J => (hG'.2.2 X Y S T hT J _).2 rfl⟩⟩
  exact isDottedMovieMap_unique_of_int k hstep hmap hiso X Y T T
    (LinkCobordism.IsIsotopicRelBoundary.refl T) J J hg (hG X Y S T hT J)

open VirtualTangleDiagram in
/-- The clause on movies, given that movies of isotopic cobordisms have equal maps over `ℤ` up
to homotopy and sign.

Route: the maps are carried from `ℤ` to `k` and read among dotted cobordisms; the parts of the
right degree of the homotopies give the graded forms. -/
theorem dottedCob_functoriality_of_theorem4 (k : Type u) [CommRing k]
    (hiso : ∀ (X Y : DrawnDiagram) (hX : (ofLinkDiagram X.diagram).IsPlanar)
      (hY : (ofLinkDiagram Y.diagram).IsPlanar) (T T' : LinkCobordism X.link Y.link),
      T.IsIsotopicRelBoundary T' →
        ∀ (J : Movie T 0 X.drawing 1 Y.drawing) (J' : Movie T' 0 X.drawing 1 Y.drawing) (φ φ' : _),
          J.IsFormalMovieMap ℤ hX hY φ → J'.IsFormalMovieMap ℤ hX hY φ' →
            (toKobUpToSign ℤ).map φ = (toKobUpToSign ℤ).map φ') :
    ((∀ (X Y : DrawnDiagram) (S : LinkCobordism X.link Y.link),
        ∃ T, S.IsIsotopicRelBoundary T ∧ Nonempty (X.MovieBetween Y T)) ∧
      (∀ (X Y : DrawnDiagram) (T : LinkCobordism X.link Y.link) (J : X.MovieBetween Y T),
        J.degree = eulerCharacteristic T.carrier ∧
        ∃ f : X.dottedBracket k ⟶ Y.dottedBracket k, DrawnDiagram.IsDottedMovieMap k J f ∧
          (∃ ψ : X.GradedKhHom k Y J.degree, DrawnDiagram.IsGradedMovieMap k J ψ ∧
            ∀ ψ' : X.GradedKhHom k Y J.degree, DrawnDiagram.IsGradedFormOf k ψ' f →
              Nonempty (Homotopy ψ ψ') ∨ Nonempty (Homotopy ψ (-ψ'))) ∧
          Exists (J.IsMovieMap k) ∧
          ∀ φ χ, J.IsFormalMovieMap k X.drawing.isPlanar_ofLinkDiagram
              Y.drawing.isPlanar_ofLinkDiagram φ →
            J.IsMovieMap k χ → InducesUpToSign k φ χ) ∧
      ∃! G : ∀ X Y : DrawnDiagram, (X ⟶ Y) → (X.dottedBracket k ⟶ Y.dottedBracket k),
        (∀ X, G X X (𝟙 X) = 𝟙 _) ∧
        (∀ X Y Z (f : X ⟶ Y) (g : Y ⟶ Z), G X Z (f ≫ g) = G X Y f ≫ G Y Z g) ∧
        ∀ (X Y : DrawnDiagram) (S : CollaredCobordism X.link Y.link) (T : _),
          S.toLinkCobordism.IsIsotopicRelBoundary T →
          ∀ (J : X.MovieBetween Y T) g,
            DrawnDiagram.IsDottedMovieMap k J g ↔ g = G X Y S.toHom) := by
  have hstep : ∀ (D D' : LinkDiagram) (hD : (ofLinkDiagram D).IsPlanar)
      (hD' : (ofLinkDiagram D').IsPlanar) (s : MovieStep D D') (φ φ' : _),
      s.IsFormalStepMap k hD hD' φ → s.IsFormalStepMap k hD hD' φ' → Nonempty (Homotopy φ φ') :=
    fun _ _ _ _ _ _ _ h h' => h.nonempty_homotopy h'
  have hmap : ∀ (X Y : DrawnDiagram) (hX : (ofLinkDiagram X.diagram).IsPlanar)
      (hY : (ofLinkDiagram Y.diagram).IsPlanar) (T : LinkCobordism X.link Y.link)
      (J : Movie T 0 X.drawing 1 Y.drawing), ∃ φ, J.IsFormalMovieMap ℤ hX hY φ :=
    fun _ _ hX hY _ J => (Movie.exists_isFormalMovieMap_isHomogeneousMap
      (fun _ _ hD hD' s => s.exists_isFormalStepMap_isHomogeneousMap ℤ hD hD') J hX hY).imp
      fun _ h => h.1
  have hmap' := exists_formalMovieMap_of_int k hmap
  exact ⟨fun X Y S =>
      let ⟨T, hT, hJ⟩ := LinkCobordism.exists_isotopic_movie S X.drawing Y.drawing
      ⟨T, hT, hJ⟩,
    fun X Y T J =>
      let ⟨φ, hφ⟩ := hmap' X Y X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram T J
      let ⟨ψ, hψ⟩ := DrawnDiagram.exists_isGradedMovieMap
        (fun _ _ hD hD' s => s.exists_isFormalStepMap_isHomogeneousMap k hD hD') J
      let ⟨g, hg, hψg⟩ := hψ.exists_isGradedFormOf
      have huniq : ∀ T', T.IsIsotopicRelBoundary T' → ∀ (J' : X.MovieBetween Y T') (g : _),
          DrawnDiagram.IsDottedMovieMap k J' g → g = (toDottedKobUpToSign k).map φ :=
        fun T' hT J' _ hg =>
          (isDottedMovieMap_unique_of_int k hstep hmap hiso X Y T T' hT J J' ⟨φ, hφ, rfl⟩ hg).symm
      have hfg : DrawnDiagram.IsGradedFormOf k ψ ((toDottedKobUpToSign k).map φ) :=
        huniq T (LinkCobordism.IsIsotopicRelBoundary.refl T) J g hg ▸ hψg
      ⟨DrawnDiagram.degree_eq_eulerCharacteristic J, (toDottedKobUpToSign k).map φ, ⟨φ, hφ, rfl⟩,
        ⟨ψ, hψ, fun _ hψ' => DrawnDiagram.gradedFormOf_homotopic hfg hψ'⟩,
        Movie.exists_isMovieMap k J, fun φ' χ hφ' hχ =>
          dottedCob_movieMaps_khovanov k X Y T J φ' χ hφ' hχ⟩,
    existsUnique_dottedKh_functor_iff k hstep hmap hiso⟩

/-- Both kinds of complexes form planar algebras to which the bracket is a morphism.

Route: the operations are tensor products along the actions on dotted cobordisms, shifts added;
the proof of Theorem 2 carries over. Departure: the bracket of any filled diagram is compared with
the product at once, not crossing by crossing. -/
theorem dottedCob_planarAlgebra (k : Type u) [CommRing k] :
    ((IsPlanarAlgebra (P := DottedKob k) (fun _ => IsIsomorphic)
          (@PlanarArcDiagram.dottedKobOp k _) ∧
      IsPlanarAlgebra (P := DottedKob k) (fun _ => FiniteLengthComplex.IsHomotopyEquivalent)
        (@PlanarArcDiagram.dottedKobOp k _) ∧
      IsTangleAlgebraHom (fun _ => FiniteLengthComplex.IsHomotopyEquivalent)
        (@PlanarArcDiagram.dottedKobOp k _) (@dottedKobBracket k _)) ∧
      IsPlanarAlgebra (P := GradedDottedKob k) (fun _ => IsIsomorphic)
        (@PlanarArcDiagram.gradedKobOp k _) ∧
      IsPlanarAlgebra (P := GradedDottedKob k) (fun _ => FiniteLengthComplex.IsHomotopyEquivalent)
        (@PlanarArcDiagram.gradedKobOp k _) ∧
      IsTangleAlgebraHom (fun _ => FiniteLengthComplex.IsHomotopyEquivalent)
        (@PlanarArcDiagram.gradedKobOp k _) (@gradedKobBracket k _)) :=
  ⟨⟨(isPlanarAlgebra_dottedKob k).1, (isPlanarAlgebra_dottedKob k).2,
      isTangleAlgebraHom_dottedKobBracket k⟩,
    (isPlanarAlgebra_gradedKob k).1, (isPlanarAlgebra_gradedKob k).2,
    isTangleAlgebraHom_gradedKobBracket k⟩

/-- The remark on dotted cobordisms holds.

Route: S, T and 4Tu follow from the dotted relations (`localRelations_follow`). The results that
§11.2 carries over: planar algebras with invariance of both brackets (`dottedCob_planarAlgebra`),
cobordisms (Theorem 4 over `ℤ`, which is
`LinkCobordism.toKobUpToSign_map_eq_of_isIsotopicRelBoundary`, changed to `k` by
`Movie.nonempty_homotopy_changeRingHom`, with `DrawnDiagram.degree_eq_eulerCharacteristic` for the
degree and `DrawnDiagram.gradedFormOf_homotopic` for graded maps), the Euler characteristic
(`skeinClass_bijective_and_eulerCharacteristic`). Theorem 5 on cobordisms of tangle diagrams is
`TangleCobordism.exists_isCanopolyMorphism`. Parts (1) and (2): `discSpan_eq_top`,
`khovanovTQFTIso`, `tautologicalComplex_d_chainDiscs`, `exists_discComplex_homology`, and on maps
`dottedCob_movieMaps_khovanov`. Departures: the theorems are transported along the functor to
dotted cobordisms instead of being proved again there; cobordisms are abstract surfaces as §11.3
allows; maps of cobordisms of tangle diagrams are found from maps of link cobordisms, by surfaces
with small columns and by closing with a mirror image, instead of by movie moves of tangles. -/
theorem dottedCob_khovanovHomology_proved (k : Type u) [CommRing k] :
    (HoldsInDottedCob (localRelations k) ∧
      ∀ n : ℕ, (UndottedCob.toDotted k n).Linear k ∧
        (∀ S : UndottedCob k n, ((UndottedCob.toDotted k n).obj S).smoothing = S.smoothing) ∧
        ∀ S T : DottedCob k n,
          (DirectSum.IsInternal fun d : ℤ => DottedCob.homogeneous k d S T) ∧
          (Submodule.span k (DottedCob.ofCobordism '' Set.ofPred Cobordism.IsDottedDiscs) :
            Submodule k (S ⟶ T)) = ⊤) ∧
    ((IsPlanarAlgebra (P := DottedKob k) (fun _ => IsIsomorphic)
          (@PlanarArcDiagram.dottedKobOp k _) ∧
      IsPlanarAlgebra (P := DottedKob k) (fun _ => FiniteLengthComplex.IsHomotopyEquivalent)
        (@PlanarArcDiagram.dottedKobOp k _) ∧
      IsTangleAlgebraHom (fun _ => FiniteLengthComplex.IsHomotopyEquivalent)
        (@PlanarArcDiagram.dottedKobOp k _) (@dottedKobBracket k _)) ∧
      IsPlanarAlgebra (P := GradedDottedKob k) (fun _ => IsIsomorphic)
        (@PlanarArcDiagram.gradedKobOp k _) ∧
      IsPlanarAlgebra (P := GradedDottedKob k) (fun _ => FiniteLengthComplex.IsHomotopyEquivalent)
        (@PlanarArcDiagram.gradedKobOp k _) ∧
      IsTangleAlgebraHom (fun _ => FiniteLengthComplex.IsHomotopyEquivalent)
        (@PlanarArcDiagram.gradedKobOp k _) (@gradedKobBracket k _)) ∧
    ((∀ (X Y : DrawnDiagram) (S : LinkCobordism X.link Y.link),
        ∃ T, S.IsIsotopicRelBoundary T ∧ Nonempty (X.MovieBetween Y T)) ∧
      (∀ (X Y : DrawnDiagram) (T : LinkCobordism X.link Y.link) (J : X.MovieBetween Y T),
        J.degree = eulerCharacteristic T.carrier ∧
        ∃ f : X.dottedBracket k ⟶ Y.dottedBracket k, DrawnDiagram.IsDottedMovieMap k J f ∧
          (∃ ψ : X.GradedKhHom k Y J.degree, DrawnDiagram.IsGradedMovieMap k J ψ ∧
            ∀ ψ' : X.GradedKhHom k Y J.degree, DrawnDiagram.IsGradedFormOf k ψ' f →
              Nonempty (Homotopy ψ ψ') ∨ Nonempty (Homotopy ψ (-ψ'))) ∧
          Exists (J.IsMovieMap k) ∧
          ∀ φ χ, J.IsFormalMovieMap k X.drawing.isPlanar_ofLinkDiagram
              Y.drawing.isPlanar_ofLinkDiagram φ →
            J.IsMovieMap k χ → InducesUpToSign k φ χ) ∧
      ∃! G : ∀ X Y : DrawnDiagram, (X ⟶ Y) → (X.dottedBracket k ⟶ Y.dottedBracket k),
        (∀ X, G X X (𝟙 X) = 𝟙 _) ∧
        (∀ X Y Z (f : X ⟶ Y) (g : Y ⟶ Z), G X Z (f ≫ g) = G X Y f ≫ G Y Z g) ∧
        ∀ (X Y : DrawnDiagram) (S : CollaredCobordism X.link Y.link) (T : _),
          S.toLinkCobordism.IsIsotopicRelBoundary T →
          ∀ (J : X.MovieBetween Y T) g, DrawnDiagram.IsDottedMovieMap k J g ↔ g = G X Y S.toHom) ∧
    (∃ K,
      TangleCobordism.IsCanopolyMorphism K ∧ TangleCobordism.RestrictsToMovieMaps K ∧
      (∀ X Y c r b (W W' : DrawnTangle b) (C : TangleCobordism X Y c r W W'),
        DrawnTangle.IsOfDegree k (K C) C.degree) ∧
      ∀ K', TangleCobordism.IsCanopolyMorphism K' →
        TangleCobordism.RestrictsToMovieMaps K' →
        ∀ X Y c r b (W W' : DrawnTangle b) (C : TangleCobordism X Y c r W W'),
          DrawnTangle.IsDottedEqual k (K' C) (K C)) ∧
    (∀ b : ℕ, Function.Bijective (skeinClass k b) ∧
      ∀ (D : VirtualTangleDiagram b) (hD : D.IsPlanar),
        TraceGroup.eulerCharacteristic (D.gradedBracket k hD) = skeinClass k b (skeinJones k D)) ∧
    (∃ e : khovanovTQFT k ≅ LocalCob.tautologicalFunctor (LocalCob.mk Smoothing.empty),
      ∀ T : DottedCob k 0, (e.hom.app T).hom = discMap k T) ∧
    ∀ (D : LinkDiagram) (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar),
      let C := (tautologicalComplexFunctor k).obj
        ((toDottedComplex k 0).obj
        ((VirtualTangleDiagram.ofLinkDiagram D).bracket k hD))
      ∀ i : ℤ,
        Set.BijOn (chainDiscs k hD i) ↑(⨆ j, khovanovChains k D i j) Set.univ ∧
        (∀ j, ∀ v ∈ khovanovChains k D i j, ∀ B, chainDiscs k hD i v B ∈
          DottedCob.homogeneous k (j - (i + D.writhe)) _ _) ∧
        C.d i (i + 1) ∘ chainDiscs k hD i =
          chainDiscs k hD (i + 1) ∘ khovanovDifferential k D ∧
        ∃ h : DirectSum ℤ (khovanovHomology k D i) ≃ₗ[k] C.homology i,
          ∀ (j : ℤ) (z : khovanovCycles k D i j), ∃ c : C.cycles i,
            C.iCycles i c = chainDiscs k hD i z.1 ∧
              h (DirectSum.of (khovanovHomology k D i) j (Submodule.Quotient.mk z)) =
                C.homologyπ i c :=
  ⟨⟨(dottedCob_relations_and_grading k).1, fun n =>
      ⟨((dottedCob_relations_and_grading k).2.1 n).1, ((dottedCob_relations_and_grading k).2.1 n).2,
        fun S T => ⟨(dottedCob_relations_and_grading k).2.2 n S T,
          (dottedCob_discs_and_khovanovComplex k).1 n S T⟩⟩⟩,
    dottedCob_planarAlgebra k,
    dottedCob_functoriality_of_theorem4 k fun _ _ _ _ _ _ hT J J' _ _ hφ hφ' =>
      LinkCobordism.toKobUpToSign_map_eq_of_isIsotopicRelBoundary _ _ _ _ _ _ hT J J' _ _ hφ hφ',
    TangleCobordism.exists_isCanopolyMorphism k,
    fun b => skeinClass_bijective_and_eulerCharacteristic k b,
    (dottedCob_discs_and_khovanovComplex k).2.1, (dottedCob_discs_and_khovanovComplex k).2.2⟩

end Canon.BarNatan
