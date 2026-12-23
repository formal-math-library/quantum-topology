import Canon.Diagram.Witnesses.Standard
import Canon.Khovanov.SkewCubeComplex
import Canon.Published3.Khovanov.OddCube
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Tests of the odd Khovanov cube in one quantum degree

* The objects are the products of the right numbers of circles, the maps are the signed edge maps;
* the complex of the cube is the part of quantum degree `j` of the complex of odd Khovanov homology;
* values: the ranks of the objects, and those for the Hopf link.
-/

namespace Published3.OddKhovanov

open Diagram _root_.OddKhovanov CategoryTheory Limits

universe u

variable {R : Type u} [CommRing R] {D : PD} (o : D.Orientation) (a : Arrows D) {ε : Edge D → ℤˣ}
  (h : IsAnticommuting a ε) (j : ℤ)

/-- The number of crossings with the 1-resolution in the resolution of a set. -/
theorem card_stateOfSet (L : Finset D.Crossing) :
    (Finset.univ.filter fun c => D.stateOfSet L c = true).card = L.card := by
  congr 1
  ext c
  simp [PD.stateOfSet]

/-- Property. The chains of the object at the set `L` are the elements of the exterior algebra on
the circles of the resolution of `L` that are sums of products of `k` circles, for the `k` with
`#circles - 2 k + |L| + n₊ - 2 n₋ = j`. -/
theorem cubePiece_eq (L : Finset D.Crossing) : cubePiece R o j L =
    (⨆ (k : ℕ) (_ : (Fintype.card (D.Circle (D.stateOfSet L)) : ℤ) - 2 * k + L.card +
      (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card = j),
      ⋀[R]^k (D.Circle (D.stateOfSet L) →₀ R)).map
        (LinearMap.single R (CircleExterior R D) (D.stateOfSet L)) := by
  apply le_antisymm
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    refine ⟨x, ?_, rfl⟩
    have h1 := hx (D.stateOfSet L) trivial
    simpa [card_stateOfSet] using h1
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨x, rfl⟩, (iSup₂_le fun k hk y hy => ?_ : _ ≤ (chainPiece R D o _ j).comap
      (LinearMap.single R (CircleExterior R D) (D.stateOfSet L))) hx⟩
    exact KhovanovOdd.single_mem_chainPiece o hy (by rw [card_stateOfSet])
      (by rw [card_stateOfSet]; exact hk)

/-- Property. The map of the edge `e` that adds a crossing to `L` is `ε(e) F_e`. -/
theorem oddCube_map_single {L : Finset D.Crossing} {c : D.Crossing} (hc : c ∉ L)
    (x : (oddCube R o a ε h j).obj L) (y : CircleExterior R D (D.stateOfSet L))
    (hx : cubeChain R o j L x = LinearMap.single R (CircleExterior R D) (D.stateOfSet L) y) :
    cubeChain R o j (insert c L) (((oddCube R o a ε h j).map L c hc).hom x) =
      LinearMap.single R (CircleExterior R D) (edgeOfSet hc).target
        (((ε (edgeOfSet hc) : ℤ) : R) • edgeMap R a (edgeOfSet hc) y) := by
  refine (cubeChain_cubeMap R o a ε j hc x).trans ?_
  rw [hx, map_smul]
  exact congrArg (fun z => ((ε (edgeOfSet hc) : ℤ) : R) • LinearMap.single R (CircleExterior R D)
    (edgeOfSet hc).target (edgeMap R a (edgeOfSet hc) z)) (Pi.single_eq_same _ y)

/-- Property. On the object at `L` the differential `∂_ε` of the chain group is the sum of the maps
of the edges that start at `L`. -/
theorem differential_cubeChain (L : Finset D.Crossing) (x : (oddCube R o a ε h j).obj L) :
    differential R a ε (cubeChain R o j L x) = ∑ c : {c : D.Crossing // c ∉ L},
      cubeChain R o j (insert c.1 L) (((oddCube R o a ε h j).map L c.1 c.2).hom x) := by
  rw [differential, LinearMap.sum_apply]
  refine (Fintype.sum_of_injective (fun c : {c : D.Crossing // c ∉ L} => edgeOfSet c.2)
    (fun c b hcb => Subtype.ext (congrArg (fun e : Edge D => e.1.2) hcb)) _ _
    (fun e he => ?_) fun c => ?_).symm
  · obtain ⟨⟨y, hy⟩, -⟩ := x.2
    have hs : e.source ≠ D.stateOfSet L := by
      refine fun hs => he ⟨⟨e.1.2, fun hm => ?_⟩, Subtype.ext (Prod.ext hs.symm rfl)⟩
      have h1 := e.2
      rw [show e.1.1 = D.stateOfSet L from hs] at h1
      exact absurd (decide_eq_false_iff_not.1 h1) (not_not.2 hm)
    have h0 : cubeChain R o j L x e.source = 0 :=
      (congrFun hy e.source).symm.trans (Pi.single_eq_of_ne hs y)
    rw [LinearMap.smul_apply]
    refine smul_eq_zero_of_right _ ?_
    exact (congrArg (fun z => LinearMap.single R (CircleExterior R D) e.target (edgeMap R a e z))
      h0).trans (by rw [map_zero, map_zero])
  · exact (cubeChain_cubeMap R o a ε j c.2 x)

/-- The chain of an element of the complex of the cube. -/
noncomputable def complexChain (i : ℤ) :
    (oddCube R o a ε h j).totalComplex.X i ⟶ ModuleCat.of R (ChainGroup R D) :=
  biproduct.desc fun L : {L : Finset D.Crossing // (L.card : ℤ) = i} =>
    ModuleCat.ofHom (cubeChain R o j L.1)

/-- The differential of the complex of the cube on the summand of a set. -/
theorem ι_totalComplex_d (i : ℤ) (L : {L : Finset D.Crossing // (L.card : ℤ) = i}) :
    biproduct.ι (fun L : {L : Finset D.Crossing // (L.card : ℤ) = i} =>
        (oddCube R o a ε h j).obj L.1) L ≫ (oddCube R o a ε h j).totalComplex.d i (i + 1) =
      ∑ c : {c : D.Crossing // c ∉ L.1}, (oddCube R o a ε h j).map L.1 c.1 c.2 ≫
        biproduct.ι (fun L : {L : Finset D.Crossing // (L.card : ℤ) = i + 1} =>
            (oddCube R o a ε h j).obj L.1)
          ⟨insert c.1 L.1, KhovanovB.SkewCube.natCast_card_insert c.2 L.2⟩ := by
  unfold KhovanovB.SkewCube.totalComplex
  dsimp only [CochainComplex.of]
  rw [CochainComplex.of_d]
  exact biproduct.ι_desc _ L

/-- Property. The differential of the complex of the cube is the differential `∂_ε` of odd Khovanov
homology. -/
theorem complexChain_differential (i : ℤ) :
    (oddCube R o a ε h j).totalComplex.d i (i + 1) ≫ complexChain o a h j (i + 1) =
      complexChain o a h j i ≫ ModuleCat.ofHom (differential R a ε) := by
  refine biproduct.hom_ext' _ _ fun L => ?_
  have h1 : biproduct.ι (fun L : {L : Finset D.Crossing // (L.card : ℤ) = i} =>
      (oddCube R o a ε h j).obj L.1) L ≫ complexChain o a h j i =
      ModuleCat.ofHom (cubeChain R o j L.1) := biproduct.ι_desc _ L
  have h2 : ∀ c : {c : D.Crossing // c ∉ L.1},
      biproduct.ι (fun L : {L : Finset D.Crossing // (L.card : ℤ) = i + 1} =>
        (oddCube R o a ε h j).obj L.1)
          ⟨insert c.1 L.1, KhovanovB.SkewCube.natCast_card_insert c.2 L.2⟩ ≫
        complexChain o a h j (i + 1) = ModuleCat.ofHom (cubeChain R o j (insert c.1 L.1)) :=
    fun c => biproduct.ι_desc _ _
  have h3 : (∑ c : {c : D.Crossing // c ∉ L.1}, (oddCube R o a ε h j).map L.1 c.1 c.2 ≫
        biproduct.ι (fun L : {L : Finset D.Crossing // (L.card : ℤ) = i + 1} =>
            (oddCube R o a ε h j).obj L.1)
          ⟨insert c.1 L.1, KhovanovB.SkewCube.natCast_card_insert c.2 L.2⟩) ≫
      (show (⨁ fun L : {L : Finset D.Crossing // (L.card : ℤ) = i + 1} =>
        (oddCube R o a ε h j).obj L.1) ⟶ _ from complexChain o a h j (i + 1)) =
      ∑ c : {c : D.Crossing // c ∉ L.1}, (oddCube R o a ε h j).map L.1 c.1 c.2 ≫
        ModuleCat.ofHom (cubeChain R o j (insert c.1 L.1)) := by
    rw [Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun c _ => (Category.assoc _ _ _).trans (congrArg _ (h2 c))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ complexChain o a h j (i + 1))
    (ι_totalComplex_d o a h j i L)).trans (h3.trans (Eq.trans ?_
      ((congrArg (· ≫ ModuleCat.ofHom (differential R a ε)) h1).symm.trans
        (Category.assoc _ _ _)))))
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine Eq.trans ?_ (differential_cubeChain o a h j L.1 x).symm
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  rfl

/-- The chain of an element of the complex is the sum of the chains of its components. -/
theorem complexChain_apply (i : ℤ) (x : (oddCube R o a ε h j).totalComplex.X i) :
    (complexChain o a h j i).hom x = ∑ L : {L : Finset D.Crossing // (L.card : ℤ) = i},
      cubeChain R o j L.1 ((biproduct.π (fun L : {L : Finset D.Crossing // (L.card : ℤ) = i} =>
        (oddCube R o a ε h j).obj L.1) L).hom x) := by
  have h1 : (complexChain o a h j i) = ∑ L : {L : Finset D.Crossing // (L.card : ℤ) = i},
      biproduct.π (fun L : {L : Finset D.Crossing // (L.card : ℤ) = i} =>
        (oddCube R o a ε h j).obj L.1) L ≫ ModuleCat.ofHom (cubeChain R o j L.1) :=
    biproduct.desc_eq
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) x
  exact h2.trans ((LinearMap.congr_fun (ModuleCat.hom_sum _ _) x).trans
    (LinearMap.sum_apply _ _ _))

/-- The chain of an element of the complex at the resolution of a set is that of its component. -/
theorem complexChain_apply_stateOfSet (i : ℤ) (x : (oddCube R o a ε h j).totalComplex.X i)
    (L : {L : Finset D.Crossing // (L.card : ℤ) = i}) :
    (complexChain o a h j i).hom x (D.stateOfSet L.1) =
      cubeChain R o j L.1 ((biproduct.π (fun L : {L : Finset D.Crossing // (L.card : ℤ) = i} =>
        (oddCube R o a ε h j).obj L.1) L).hom x) (D.stateOfSet L.1) := by
  rw [complexChain_apply, Finset.sum_apply]
  refine Finset.sum_eq_single_of_mem L (Finset.mem_univ _) fun K _ hK => ?_
  obtain ⟨⟨y, hy⟩, -⟩ := ((biproduct.π (fun L : {L : Finset D.Crossing // (L.card : ℤ) = i} =>
    (oddCube R o a ε h j).obj L.1) K).hom x).2
  refine (congrFun hy (D.stateOfSet L.1)).symm.trans (Pi.single_eq_of_ne (fun h0 => hK ?_) y)
  refine Subtype.ext (Finset.ext fun c => ?_)
  have h1 := congrFun h0 c
  simpa [PD.stateOfSet] using h1.symm

/-- Property. An element of the complex of the cube is determined by its chain. -/
theorem complexChain_injective (i : ℤ) :
    Function.Injective (complexChain (R := R) o a h j i).hom := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h1 : ∀ L : {L : Finset D.Crossing // (L.card : ℤ) = i},
      (biproduct.π (fun L : {L : Finset D.Crossing // (L.card : ℤ) = i} =>
        (oddCube R o a ε h j).obj L.1) L).hom x = 0 := fun L => by
    have h2 := complexChain_apply_stateOfSet o a h j i x L
    obtain ⟨⟨y, hy⟩, -⟩ := ((biproduct.π (fun L : {L : Finset D.Crossing // (L.card : ℤ) = i} =>
      (oddCube R o a ε h j).obj L.1) L).hom x).2
    have h3 : y = 0 := by
      refine (Pi.single_eq_same (D.stateOfSet L.1) y).symm.trans ?_
      refine (congrFun hy (D.stateOfSet L.1)).trans (h2.symm.trans ?_)
      rw [hx]
      rfl
    refine cubeChain_injective R o j L.1 (hy.symm.trans ?_)
    exact (congrArg _ h3).trans ((map_zero _).trans (map_zero (cubeChain R o j L.1)).symm)
  have h4 : x = _ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (biproduct.total
    (f := fun L : {L : Finset D.Crossing // (L.card : ℤ) = i} =>
      (oddCube R o a ε h j).obj L.1)).symm) x
  refine h4.trans ((LinearMap.congr_fun (ModuleCat.hom_sum _ _) x).trans
    ((LinearMap.sum_apply _ _ _).trans (Finset.sum_eq_zero fun L _ => ?_)))
  exact (congrArg (biproduct.ι (fun L : {L : Finset D.Crossing // (L.card : ℤ) = i} =>
    (oddCube R o a ε h j).obj L.1) L).hom (h1 L)).trans (map_zero _)

/-- Property. The chains of the elements of degree `i` of the complex of the cube are those of
homological degree `i - n₋` and quantum degree `j`. -/
theorem range_complexChain (i : ℤ) : LinearMap.range (complexChain o a h j i).hom =
    chainPiece R D o (i - (Finset.univ.filter fun c => D.sign o c = -1).card) j := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [complexChain_apply]
    refine Submodule.sum_mem _ fun L _ => ?_
    have h1 := ((biproduct.π (fun L : {L : Finset D.Crossing // (L.card : ℤ) = i} =>
      (oddCube R o a ε h j).obj L.1) L).hom x).2.2
    rw [L.2] at h1
    exact h1
  · intro f hf
    have h1 : f = ∑ L : {L : Finset D.Crossing // (L.card : ℤ) = i},
        LinearMap.single R (CircleExterior R D) (D.stateOfSet L.1) (f (D.stateOfSet L.1)) := by
      funext t
      obtain ⟨K, rfl⟩ : ∃ K, D.stateOfSet K = t :=
        ⟨Finset.univ.filter fun c => t c = true, by funext c; simp [PD.stateOfSet]⟩
      have hne : ∀ L : Finset D.Crossing, L ≠ K → D.stateOfSet K ≠ D.stateOfSet L := by
        refine fun L hL h0 => hL (Finset.ext fun c => ?_)
        have h1 := congrFun h0 c
        simpa [PD.stateOfSet] using h1.symm
      rw [Finset.sum_apply]
      by_cases hc : (K.card : ℤ) = i
      · refine ((Finset.sum_eq_single_of_mem ⟨K, hc⟩ (Finset.mem_univ _) fun L _ hL => ?_).trans
          (Pi.single_eq_same _ _)).symm
        exact Pi.single_eq_of_ne (hne L.1 fun h0 => hL (Subtype.ext h0)) _
      · rw [Finset.sum_eq_zero fun L _ => Pi.single_eq_of_ne
          (hne L.1 fun h0 => hc (by rw [← h0, L.2])) _]
        have h2 := hf (D.stateOfSet K) trivial
        simpa [card_stateOfSet, hc] using h2
    rw [h1]
    refine Submodule.sum_mem _ fun L _ => ?_
    have h2 : LinearMap.single R (CircleExterior R D) (D.stateOfSet L.1) (f (D.stateOfSet L.1)) ∈
        cubePiece R o j L.1 := by
      rw [cubePiece_eq]
      refine ⟨_, ?_, rfl⟩
      have h3 := hf (D.stateOfSet L.1) trivial
      simpa [card_stateOfSet, L.2] using h3
    exact ⟨(biproduct.ι (fun L : {L : Finset D.Crossing // (L.card : ℤ) = i} =>
      (oddCube R o a ε h j).obj L.1) L).hom ⟨_, h2⟩, LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom (biproduct.ι_desc (f := fun L : {L : Finset D.Crossing //
          (L.card : ℤ) = i} => (oddCube R o a ε h j).obj L.1) _ L)) ⟨_, h2⟩⟩

/-- Value. If products of `k` circles of the resolution of `L` have quantum degree `j`, the object
at `L` is free of rank `#circles choose k`. -/
theorem finrank_obj [Nontrivial R] (L : Finset D.Crossing) (k : ℕ)
    (hk : (Fintype.card (D.Circle (D.stateOfSet L)) : ℤ) - 2 * k + L.card +
      (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card = j) :
    Module.finrank R ((oddCube R o a ε h j).obj L) =
      (Fintype.card (D.Circle (D.stateOfSet L))).choose k := by
  have h1 : cubePiece R o j L = (⋀[R]^k (D.Circle (D.stateOfSet L) →₀ R)).map
      (LinearMap.single R (CircleExterior R D) (D.stateOfSet L)) := by
    rw [cubePiece_eq]
    congr 1
    refine le_antisymm (iSup₂_le fun l hl => ?_) (le_iSup₂_of_le k hk le_rfl)
    obtain rfl : l = k := by omega
    exact le_rfl
  change Module.finrank R (cubePiece R o j L) = _
  rw [h1]
  refine (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
    (Pi.single_injective (D.stateOfSet L)) _)).symm.trans ?_
  rw [exteriorPower.finrank_eq, Module.finrank_finsupp_self]

/-- Value. For the Hopf link with two positive crossings, the cube in quantum degree `2` has the
ranks `2`, `1`, `1`, `1`. -/
theorem finrank_obj_hopf (a : Arrows Example.hopf) (ε : Edge Example.hopf → ℤˣ)
    (h : IsAnticommuting a ε) (L : Finset Example.hopf.Crossing) :
    Module.finrank ℤ ((oddCube ℤ Example.hopfOrientation a ε h 2).obj L) =
      if L = ∅ then 2 else 1 := by
  have key : ∀ L : Finset Example.hopf.Crossing,
      (Fintype.card (Example.hopf.Circle (Example.hopf.stateOfSet L)) : ℤ) -
          2 * (if L.card = 2 then 2 else 1 : ℕ) + L.card +
        (Finset.univ.filter fun c => Example.hopf.sign Example.hopfOrientation c = 1).card -
          2 * (Finset.univ.filter fun c => Example.hopf.sign Example.hopfOrientation c = -1).card =
            2 ∧ (Fintype.card (Example.hopf.Circle (Example.hopf.stateOfSet L))).choose
        (if L.card = 2 then 2 else 1) = if L = ∅ then 2 else 1 := by
    decide +kernel
  rw [finrank_obj Example.hopfOrientation a h 2 L _ (key L).1]
  exact (key L).2

/-- Value. For the diagram of the unknot with one positive crossing `c`, whose edge `e` merges two
circles, the map of the cube in quantum degree `3` sends `1` to `ε(e)`. -/
theorem oddCube_map_kink (a : Arrows Example.kink) (ε : Edge Example.kink → ℤˣ)
    (h : IsAnticommuting a ε) (c : Example.kink.Crossing)
    (x : (oddCube ℤ Example.kinkOrientation a ε h 3).obj ∅)
    (hx : cubeChain ℤ Example.kinkOrientation 3 ∅ x =
      LinearMap.single ℤ (CircleExterior ℤ Example.kink) (Example.kink.stateOfSet ∅) 1) :
    cubeChain ℤ Example.kinkOrientation 3 (insert c ∅)
      (((oddCube ℤ Example.kinkOrientation a ε h 3).map ∅ c (Finset.notMem_empty c)).hom x) =
      (ε (edgeOfSet (Finset.notMem_empty c)) : ℤ) •
        LinearMap.single ℤ (CircleExterior ℤ Example.kink)
          (Example.kink.stateOfSet (insert c ∅)) 1 := by
  have h1 : ∀ c : Example.kink.Crossing, ¬ (edgeOfSet (Finset.notMem_empty c)).IsSplit := by
    decide +kernel
  have h2 : edgeMap ℤ a (edgeOfSet (Finset.notMem_empty c)) 1 = 1 := by
    rw [edgeMap, if_neg (h1 c)]
    exact map_one (transferHom ℤ Example.kink _ _)
  rw [oddCube_map_single Example.kinkOrientation a h 3 _ x 1 hx, map_smul]
  refine (congrArg (fun z => (ε (edgeOfSet (Finset.notMem_empty c)) : ℤ) •
    LinearMap.single ℤ (CircleExterior ℤ Example.kink)
      (edgeOfSet (Finset.notMem_empty c)).target z) h2).trans ?_
  exact congrArg (fun s => (ε (edgeOfSet (Finset.notMem_empty c)) : ℤ) •
    LinearMap.single ℤ (CircleExterior ℤ Example.kink) s 1)
      (target_edgeOfSet (Finset.notMem_empty c))

end Published3.OddKhovanov
