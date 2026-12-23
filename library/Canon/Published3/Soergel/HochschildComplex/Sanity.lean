import Canon.Published3.Soergel.HochschildComplex
import Canon.Lemmas.Soergel.Yified.Reduction
import Canon.Published3.Soergel.HochschildMap.Sanity
import Canon.RingTheory.Koszul.Ordered
import Canon.Soergel.Hochschild.Sanity
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Tests for the Koszul complex and the complex of Hochschild cohomology groups

* the cohomology of the Koszul complex is Hochschild cohomology, and its differential is the one of
  the Koszul complex of the commuting operators `m ↦ x_i m - m x_i`;
* the cohomology of the complex of Hochschild cohomology groups is the triply graded homology;
* in all degrees together the complex is the triply graded complex `HochschildTotal` of the
  library, and likewise for the induced maps;
* chain maps: identities, composites, and homotopy equivalences, which induce homotopy equivalences;
* the polynomial ring, whose complex has one term, and the cone of its identity, whose complex has
  two non-zero terms and no cohomology.
-/

namespace Published3.HochschildComplexSanity

open CategoryTheory Soergel BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The homology of a complex of modules is the kernel of one differential modulo the image of the
one before it. -/
theorem nonempty_homology_equiv (K : CochainComplex (ModuleCat k) ℤ) (i j l : ℤ) (hi : i + 1 = j)
    (hl : j + 1 = l) :
    Nonempty ((↥(LinearMap.ker (K.d j l).hom) ⧸
      (LinearMap.range (K.d i j).hom).submoduleOf (LinearMap.ker (K.d j l).hom)) ≃ₗ[k]
        K.homology j) := by
  have e := (K.homologyIsoSc' i j l ((ComplexShape.up ℤ).prev_eq' hi)
    ((ComplexShape.up ℤ).next_eq' hl)).trans (K.sc' i j l).moduleCatHomologyIso
  refine ⟨(Submodule.quotEquivOfEq _ _ ?_).trans e.toLinearEquiv.symm⟩
  exact (LinearMap.range_codRestrict _ _ _).symm

/-- The differential of the Koszul complex. -/
theorem koszulComplex_d (M : BimoduleComplex k n) (a b : ℤ) {j j' : ℤ} (h : j + 1 = j')
    (φ : M.hochschildCochain a j b) :
    (((koszulComplex M a b).d j j').hom φ : M.hochschildCochain a j' b).1 = M.koszulD φ.1 := by
  change ((dite _ _ _ : ModuleCat.of k (M.hochschildCochain a j b) ⟶
    ModuleCat.of k (M.hochschildCochain a j' b)).hom φ).1 = _
  rw [dif_pos h]
  rfl

/-- The endomorphism `m ↦ x_i m - m x_i` of the abelian group of a bimodule. -/
abbrev commutator (M : BimoduleComplex k n) (i : Fin n) : AddMonoid.End M.carrier :=
  (M.xl i - M.xr i).toAddMonoidHom

/-- These endomorphisms commute. -/
theorem pairwise_commute_commutator (M : BimoduleComplex k n) :
    Pairwise fun i i' : Fin n => Commute (commutator M i) (commutator M i') :=
  fun i i' _ => AddMonoidHom.ext (M.theta_comm_apply i i')

/-- The differential of the Koszul complex is the one of the cohomological Koszul complex of these
commuting endomorphisms. -/
theorem koszulComplex_d_eq (M : BimoduleComplex k n) (a b : ℤ) (m : ℕ)
    (φ : M.hochschildCochain a m b) (T : {T : Finset (Fin n) // T.card = m + 1}) :
    (((koszulComplex M a b).d m (m + 1)).hom φ : M.hochschildCochain a (m + 1) b).1 T.1 =
      ((AddMonoid.End.koszulComplexes (commutator M) (pairwise_commute_commutator M)).1.d m
        (m + 1)).hom (fun S => φ.1 S.1) T := by
  rw [koszulComplex_d M a b rfl]
  have h := CochainComplex.of_d
    (fun k => AddCommGrpCat.of ({S : Finset (Fin n) // S.card = k} → M.carrier))
    (fun k => AddCommGrpCat.ofHom (AddMonoid.End.koszulCochainMap (commutator M) k)) m
  refine Eq.trans ?_ (congrArg (fun g => g.hom (fun S => φ.1 S.1) T) h).symm
  exact (koszulD_apply M φ.1 T.1).trans (Finset.sum_attach T.1 fun i =>
    koszulSign T.1 i • M.theta i (φ.1 (T.1.erase i))).symm

/-- The cohomology of the Koszul complex is Hochschild cohomology. -/
theorem koszulComplex_homology (M : BimoduleComplex k n) (a j b : ℤ) :
    Nonempty (M.hochschildCohomology a j b ≃ₗ[k] (koszulComplex M a b).homology j) := by
  obtain ⟨e⟩ := nonempty_homology_equiv (koszulComplex M a b) (j - 1) j (j + 1)
    (sub_add_cancel j 1) rfl
  let c : M.hochschildCocycle a j b ≃ₗ[k] LinearMap.ker ((koszulComplex M a b).d j (j + 1)).hom :=
    { toFun := fun φ => ⟨⟨φ.1, φ.2.1⟩, Subtype.ext ((koszulComplex_d M a b rfl _).trans φ.2.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun φ => ⟨φ.1.1, φ.1.2,
        (koszulComplex_d M a b rfl φ.1).symm.trans (congrArg Subtype.val φ.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨(Submodule.Quotient.equiv _ _ c ?_).trans e⟩
  ext φ
  constructor
  · rintro ⟨_, ⟨ψ, hψ, h⟩, rfl⟩
    exact ⟨⟨ψ, hψ⟩, Subtype.ext ((koszulComplex_d M a b (sub_add_cancel j 1) _).trans h)⟩
  · rintro ⟨ψ, h⟩
    exact ⟨c.symm φ, ⟨ψ.1, ψ.2, (koszulComplex_d M a b (sub_add_cancel j 1) ψ).symm.trans
      (congrArg Subtype.val h)⟩, c.apply_symm_apply φ⟩

/-- The cohomology of the complex of Hochschild cohomology groups is the triply graded homology. -/
theorem hochschildComplex_homology (M : BimoduleComplex k n) (a j b : ℤ) :
    Nonempty (HHH M a j b ≃ₗ[k] (hochschildComplex M a j).homology b) := by
  have e := nonempty_homology_equiv (hochschildComplex M a j) (b - 1) b (b + 1)
    (sub_add_cancel b 1) rfl
  have h1 : ((hochschildComplex M a j).d b (b + 1)).hom = M.hochschildMap a j b (b + 1) rfl :=
    congrArg ModuleCat.Hom.hom (dif_pos rfl)
  have h2 : ((hochschildComplex M a j).d (b - 1) b).hom =
      M.hochschildMap a j (b - 1) b (sub_add_cancel b 1) :=
    congrArg ModuleCat.Hom.hom (dif_pos (sub_add_cancel b 1))
  rw [h1, h2] at e
  exact e

/-- The groups of the complex are the parts of the triply graded complex of Hochschild cohomology,
with its differential, and the map induced by a chain map is the one in all degrees together. -/
theorem incl_hochschildTotal {M N : BimoduleComplex k n} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N 0 0 f) (hd : ∀ m, f (M.d m) = N.d (f m)) (a j b : ℤ) :
    (Function.Injective (M.hochschildCohomologyIncl a j b) ∧
      LinearMap.range (M.hochschildCohomologyIncl a j b) =
        (M.HochschildTotal Finset.univ).piece a j b) ∧
    (∀ z : (hochschildComplex M a j).X b, (M.HochschildTotal Finset.univ).d
        (M.hochschildCohomologyIncl a j b z) =
      M.hochschildCohomologyIncl a j (b + 1) ((hochschildComplex M a j).d b (b + 1) z)) ∧
    ∀ z : (hochschildComplex M a j).X b, hochschildTotalMap hf Finset.univ
        (M.hochschildCohomologyIncl a j b z) =
      N.hochschildCohomologyIncl a j b ((hochschildComplexMap hf hd a j).f b z) := by
  refine ⟨⟨M.hochschildCohomologyIncl_injective a j b, M.range_hochschildCohomologyIncl a j b⟩,
    fun z => ?_, fun z => ?_⟩
  · rw [show (hochschildComplex M a j).d b (b + 1) = ModuleCat.ofHom (M.hochschildMap a j b _ rfl)
      from dif_pos rfl]
    exact M.hochschildDifferential_incl a j b (b + 1) rfl z
  · obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b z
    rfl

/-- The identity induces the identity. -/
theorem map_id (M : BimoduleComplex k n) (h : IsBimodHom M M 0 0 LinearMap.id) (a j : ℤ) :
    hochschildComplexMap h (fun _ => rfl) a j = 𝟙 (hochschildComplex M a j) :=
  HomologicalComplex.hom_ext _ _ fun b =>
    congrArg ModuleCat.ofHom (HochschildMapSanity.map_id M a j b)

/-- A composite of chain maps induces the composite of the induced maps. -/
theorem map_comp {M N P : BimoduleComplex k n} {f : M.carrier →ₗ[k] N.carrier}
    {g : N.carrier →ₗ[k] P.carrier} (hf : IsBimodHom M N 0 0 f) (hg : IsBimodHom N P 0 0 g)
    (hfd : ∀ m, f (M.d m) = N.d (f m)) (hgd : ∀ m, g (N.d m) = P.d (g m)) (a j : ℤ) :
    hochschildComplexMap (HochschildMapSanity.isBimodHom_comp hf hg)
        (fun m => (congrArg g (hfd m)).trans (hgd (f m))) a j =
      hochschildComplexMap hf hfd a j ≫ hochschildComplexMap hg hgd a j :=
  HomologicalComplex.hom_ext _ _ fun _ =>
    congrArg ModuleCat.ofHom (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))

/-- The components of the homotopy induced by a bimodule map of homological degree `-1`. -/
def homotopyHom {M N : BimoduleComplex k n} {s : M.carrier →ₗ[k] N.carrier}
    (hs : IsBimodHom M N 0 (-1) s) (a j b b' : ℤ) :
    (hochschildComplex M a j).X b ⟶ (hochschildComplex N a j).X b' :=
  if h : b' + 1 = b then
    ModuleCat.ofHom (hochschildCohomologyMap hs (add_zero a) (by lia : b + -1 = b') j) else 0

/-- Homotopic chain maps induce homotopic maps. -/
def homotopy {M N : BimoduleComplex k n} {f g s : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N 0 0 f) (hg : IsBimodHom M N 0 0 g) (hs : IsBimodHom M N 0 (-1) s)
    (hfd : ∀ m, f (M.d m) = N.d (f m)) (hgd : ∀ m, g (M.d m) = N.d (g m))
    (h : ∀ m, f m - g m = N.d (s m) + s (M.d m)) (a j : ℤ) :
    Homotopy (hochschildComplexMap hf hfd a j) (hochschildComplexMap hg hgd a j) where
  hom := homotopyHom hs a j
  zero b b' h := dif_neg h
  comm b := by
    have h1 : (hochschildComplex M a j).d b (b + 1) =
      ModuleCat.ofHom (M.hochschildMap a j b (b + 1) rfl) := dif_pos rfl
    have h2 : (hochschildComplex N a j).d (b - 1) b =
      ModuleCat.ofHom (N.hochschildMap a j (b - 1) b (sub_add_cancel b 1)) :=
        dif_pos (sub_add_cancel b 1)
    have h3 : homotopyHom hs a j (b + 1) b =
      ModuleCat.ofHom (hochschildCohomologyMap hs (add_zero a) (by lia) j) := dif_pos rfl
    have h4 : homotopyHom hs a j b (b - 1) =
      ModuleCat.ofHom (hochschildCohomologyMap hs (add_zero a) (by lia) j) :=
        dif_pos (sub_add_cancel b 1)
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel b (b + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (b - 1) b from sub_add_cancel b 1), h1, h2, h3, h4]
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun φ =>
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => ?_))))
    exact sub_eq_iff_eq_add.mp ((h (φ.1 I)).trans (add_comm _ _))

/-- The homotopy equivalence of the complexes of Hochschild cohomology groups induced by a homotopy
equivalence of complexes of bimodules. -/
def homotopyEquiv {M N : BimoduleComplex k n} (D : HtpyData M N) (a j : ℤ) :
    HomotopyEquiv (hochschildComplex M a j) (hochschildComplex N a j) where
  hom := hochschildComplexMap D.hf D.f_d a j
  inv := hochschildComplexMap D.hg D.g_d a j
  homotopyHomInvId := (Homotopy.ofEq (map_comp D.hf D.hg D.f_d D.g_d a j).symm).trans
    ((homotopy (HochschildMapSanity.isBimodHom_comp D.hf D.hg)
      (HochschildMapSanity.isBimodHom_id M) D.hh _ (fun _ => rfl) D.gf a j).trans
        (Homotopy.ofEq (map_id M _ a j)))
  homotopyInvHomId := (Homotopy.ofEq (map_comp D.hg D.hf D.g_d D.f_d a j).symm).trans
    ((homotopy (HochschildMapSanity.isBimodHom_comp D.hg D.hf)
      (HochschildMapSanity.isBimodHom_id N) D.hh' _ (fun _ => rfl) D.fg a j).trans
        (Homotopy.ofEq (map_id N _ a j)))

/-- The left and the right multiplication by a variable agree on the polynomial ring, and the
differential of its Koszul complex is zero. -/
theorem koszulComplex_regular_d (a b j j' : ℤ) : (koszulComplex (regular k n) a b).d j j' = 0 := by
  by_cases h : j + 1 = j'
  · refine ModuleCat.hom_ext (LinearMap.ext fun φ => Subtype.ext ((koszulComplex_d _ a b h φ).trans
      (funext fun I => ?_)))
    rw [koszulD_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [theta_apply]
    exact (congrArg (koszulSign I i • ·) (sub_self _)).trans (zsmul_zero _)
  · exact (koszulComplex _ a b).shape j j' h

/-- The bimodule of rank one in two variables on which the right action exchanges the variables:
the first differential of its Koszul complex is injective. -/
theorem koszulComplex_twistedRegular_injective (a b : ℤ) : Function.Injective
    ((koszulComplex (twistedRegular ℚ 2 (Equiv.swap 0 1)) a b).d 0 1).hom := by
  refine (injective_iff_map_eq_zero _).mpr fun φ hφ => ?_
  have hc : φ.1 ∈ (twistedRegular ℚ 2 (Equiv.swap 0 1)).hochschildCocycle a 0 b :=
    ⟨φ.2, (koszulComplex_d _ a b (zero_add 1) φ).symm.trans (congrArg Subtype.val hφ)⟩
  have h := apply_empty_mem_center _ hc
  rw [center_twistedRegular_eq_bot ℚ 2 (by decide) a b, Submodule.mem_bot] at h
  refine Subtype.ext ((eq_single_empty_of_mem_hochschildCocycle _ hc).trans ?_)
  rw [h, Pi.single_zero]
  rfl

/-- The complex of Hochschild cohomology groups of the polynomial ring in `n` variables has one
term, whose rank in internal degree `2 d - 2 j` is the number of `j`-element sets of variables times
the number of monomials of degree `d`. -/
theorem hochschildComplex_regular [Nontrivial k] (j d : ℕ) :
    Module.finrank k ((hochschildComplex (regular k n) (2 * (d : ℤ) - 2 * (j : ℤ)) j).X 0) =
        n.choose j * n.multichoose d ∧
      ∀ a j b : ℤ, b ≠ 0 → Limits.IsZero ((hochschildComplex (regular k n) a j).X b) := by
  refine ⟨?_, fun a j b hb => ?_⟩
  · exact (HHH.equivOfD (regular k n) rfl _ _ 0).finrank_eq.symm.trans (HHH.finrank_regular k n j d)
  · have := HHH.regular_subsingleton k n a j hb
    have : Subsingleton ((hochschildComplex (regular k n) a j).X b) :=
      (HHH.equivOfD (regular k n) rfl a j b).symm.injective.subsingleton
    exact ModuleCat.isZero_of_subsingleton _

/-- The cone of the identity of the polynomial ring: the complex of Hochschild cohomology groups is
not zero and it is exact. -/
theorem hochschildComplex_identityCone [Nontrivial k] :
    ¬ Limits.IsZero ((hochschildComplex (identityCone k n) 0 0).X 0) ∧
      ∀ a j b : ℤ, (hochschildComplex (identityCone k n) a j).ExactAt b := by
  refine ⟨fun h => ?_, fun a j b => ?_⟩
  · have h1 := ModuleCat.subsingleton_of_isZero h
    exact not_subsingleton_iff_nontrivial.mpr
      (hochschildCohomology_identityCone_nontrivial k n) h1
  · have := HHH_identityCone_subsingleton k n a j b
    obtain ⟨e⟩ := hochschildComplex_homology (identityCone k n) a j b
    have := e.symm.injective.subsingleton
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ b).mpr
      (ModuleCat.isZero_of_subsingleton _)

end Published3.HochschildComplexSanity
