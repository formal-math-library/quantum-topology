import Canon.Soergel.HochschildTotal
import Canon.Lemmas.Checks.Soergel.HochschildTotalExt
import Canon.Lemmas.Soergel.BottSamelson
import Canon.Lemmas.Soergel.Hochschild
import Canon.Lemmas.Soergel.HochschildOperators
import Canon.Lemmas.Soergel.Basic
import Canon.Lemmas.Soergel.Yified.Structure
import Canon.Soergel.Rouquier

/-!
# Tests for Hochschild cohomology as one module

The module is the sum of the groups `Ext` of the terms over the enveloping algebra of the polynomial
ring in the chosen variables, with the differential that functoriality gives. For all the variables
the graded pieces are the Hochschild cohomology groups of the terms and their Hochschild homology
groups of the complementary degree, with their ranks for the polynomial ring and for the bimodules
`B_i`, and for some of them those of the terms with the actions restricted to these variables; for
no variable the module is the complex itself. The differential and the exterior generators are
computed on classes, and on the polynomial ring the class of an exterior generator is not zero. The
graded pieces decompose the module, the part of Hochschild degree zero consists of the invariants,
and for two variables with the right action interchanged the first two degrees are computed.
-/

namespace Soergel.HochschildTotalSanity

noncomputable section

open Soergel BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (S : Finset (Fin n))

/-- The class of a Koszul cocycle. -/
def cls : ↥(LinearMap.ker (M.koszulOn S)) →ₗ[k] M.HochschildTotal S :=
  ((LinearMap.range (M.koszulOn S)).submoduleOf (LinearMap.ker (M.koszulOn S))).mkQ

/-- A family on the subsets of all the variables as a cochain for all the variables. -/
def restr : (Finset (Fin n) → M.carrier) →ₗ[k] M.KoszulCochains Finset.univ :=
  LinearMap.funLeft k M.carrier Subtype.val

/-- For all the variables the differential is the Koszul differential of Hochschild cohomology. -/
theorem koszulOn_restr (φ : Finset (Fin n) → M.carrier) :
    M.koszulOn Finset.univ (restr M φ) = restr M (M.koszulD φ) := by
  funext I
  rw [restr, LinearMap.funLeft_apply, koszulD_apply, koszulOn, LinearMap.sum_apply,
    Finset.sum_apply, ← Finset.sum_filter_of_ne (p := fun i => i ∈ I.1)]
  · refine Finset.sum_congr (by ext; simp) fun i hi => ?_
    rw [Module.End.mul_apply, componentwise_apply, exteriorMul_apply, if_pos hi, map_zsmul]
    rfl
  · intro i _ h
    by_contra hi
    rw [Module.End.mul_apply, componentwise_apply, exteriorMul_apply, if_neg hi, map_zero] at h
    exact h rfl

theorem restr_injective : Function.Injective (restr M) := fun _ _ h =>
  funext fun I => congrFun h ⟨I, Finset.subset_univ I⟩

/-- The projection to the part of bidegree `(c, b)`. -/
def proj (c b : ℤ) : M.carrier →ₗ[k] M.carrier :=
  Internal.scale (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
    fun p => if p = (c, b) then 1 else 0

theorem proj_of_mem {c b p q : ℤ} {m : M.carrier} (hm : m ∈ M.piece p q) :
    proj M c b m = (if (p, q) = (c, b) then (1 : k) else 0) • m :=
  Internal.scale_of_mem (fun r : ℤ × ℤ => M.piece r.1 r.2) M.isInternal _ (i := (p, q)) hm

theorem theta_mem {p q : ℤ} {m : M.carrier} (i : Fin n) (hm : m ∈ M.piece p q) :
    M.theta i m ∈ M.piece (p + 2) q :=
  sub_mem (M.xl_mem i p q m hm) (M.xr_mem i p q m hm)

theorem proj_theta (c b : ℤ) (i : Fin n) :
    proj M (c + 2) b ∘ₗ M.theta i = M.theta i ∘ₗ proj M c b := by
  refine Internal.ext_of_isInternal (fun r : ℤ × ℤ => M.piece r.1 r.2) M.isInternal ?_
  rintro ⟨p, q⟩ m hm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, proj_of_mem M (theta_mem M i hm),
    proj_of_mem M hm, map_smul]
  congr 1
  simp

theorem proj_mem (c b : ℤ) (m : M.carrier) : proj M c b m ∈ M.piece c b := by
  refine Internal.induction_of_isInternal (fun r : ℤ × ℤ => M.piece r.1 r.2) M.isInternal
    (motive := fun m => proj M c b m ∈ M.piece c b) ?_ ?_ ?_ m
  · simp
  · rintro ⟨p, q⟩ m hm
    rw [proj_of_mem M hm]
    by_cases h : (p, q) = (c, b)
    · rw [if_pos h, one_smul]
      cases h
      exact hm
    · rw [if_neg h, zero_smul]
      exact zero_mem _
  · intro v w hv hw
    rw [map_add]
    exact add_mem hv hw

/-- For all the variables the part of degree `(a, j, b)` is the Hochschild cohomology group of
that degree. -/
theorem hochschildPiece_equiv (a j b : ℤ) :
    Nonempty (M.hochschildCohomology a j b ≃ₗ[k] ↥(M.hochschildPiece Finset.univ a j b)) := by
  let g : ↥(M.hochschildCocycle a j b) →ₗ[k] M.HochschildTotal Finset.univ :=
    cls M Finset.univ ∘ₗ LinearMap.codRestrict (LinearMap.ker (M.koszulOn Finset.univ))
      (restr M ∘ₗ (M.hochschildCocycle a j b).subtype) fun φ => by
        have h0 : M.koszulD φ.1 = 0 := LinearMap.mem_ker.mp φ.2.2
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, koszulOn_restr, h0,
          map_zero]
  have hrange : LinearMap.range g = M.hochschildPiece Finset.univ a j b := by
    apply le_antisymm
    · rintro _ ⟨φ, rfl⟩
      exact ⟨_, ⟨φ.1, φ.2.1, rfl⟩, rfl⟩
    · rintro _ ⟨v, ⟨φ, hφ, hv⟩, rfl⟩
      have hv' : restr M φ = v.1 := hv
      have h0 : M.koszulD φ = 0 := restr_injective M (by
        rw [← koszulOn_restr, hv', map_zero]
        exact v.2)
      exact ⟨⟨φ, hφ, h0⟩, congrArg (cls M _) (Subtype.ext hv')⟩
  have hker : LinearMap.ker g =
      (M.hochschildCoboundary a j b).submoduleOf (M.hochschildCocycle a j b) := by
    apply le_antisymm
    · intro φ hφ
      rw [LinearMap.mem_ker] at hφ
      obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.mk_eq_zero _).mp hφ
      change M.koszulOn Finset.univ ψ = restr M φ.1 at hψ
      let ψ' : Finset (Fin n) → M.carrier := fun I => ψ ⟨I, Finset.subset_univ I⟩
      have hφψ : φ.1 = M.koszulD ψ' := restr_injective M (by
        rw [← koszulOn_restr]
        exact hψ.symm)
      refine ⟨fun I => if (I.card : ℤ) = j - 1 then proj M (a + 2 * (j - 1)) b (ψ' I) else 0,
        fun I => ⟨?_, fun hI => if_neg hI⟩, funext fun I => ?_⟩
      · dsimp only
        split
        · exact proj_mem M _ _ _
        · exact zero_mem _
      · change M.koszulD _ I = φ.1 I
        rw [koszulD_apply]
        by_cases hI : (I.card : ℤ) = j
        · have h := congrArg (proj M (a + 2 * j) b) (congrFun hφψ I)
          rw [proj_of_mem M (φ.2.1 I).1, if_pos rfl, one_smul, koszulD_apply, map_sum] at h
          rw [h]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hc : ((I.erase i).card : ℤ) = j - 1 := by
            rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩), hI]
            simp
          have ht := LinearMap.congr_fun (proj_theta M (a + 2 * (j - 1)) b i) (ψ' (I.erase i))
          rw [show a + 2 * (j - 1) + 2 = a + 2 * j by ring] at ht
          rw [if_pos hc, map_zsmul]
          exact congrArg _ ht.symm
        · rw [(φ.2.1 I).2 hI]
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [if_neg, map_zero, smul_zero]
          rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩)]
          simp only [Nat.cast_one, sub_left_inj]
          exact hI
    · rintro φ ⟨χ, _, hχ⟩
      rw [LinearMap.mem_ker]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨restr M χ, ?_⟩
      change M.koszulOn Finset.univ (restr M χ) = restr M φ.1
      rw [koszulOn_restr]
      exact congrArg (restr M) hχ
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    (g.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))⟩

theorem koszulOn_empty : M.koszulOn (∅ : Finset (Fin n)) = 0 := by
  rw [koszulOn, Finset.sum_empty]

/-- For no variable at all the module is the complex itself. -/
theorem hochschildTotal_empty :
    Function.Bijective fun m : M.carrier => cls M ∅
      ⟨fun _ => m, by rw [LinearMap.mem_ker, koszulOn_empty, LinearMap.zero_apply]⟩ := by
  constructor
  · intro m m' h
    obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.eq _).mp h
    exact sub_eq_zero.mp (congrFun
      (hψ.symm.trans (LinearMap.congr_fun (koszulOn_empty M) ψ)) ⟨∅, Finset.Subset.refl _⟩)
  · intro z
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
    refine ⟨v.1 ⟨∅, Finset.Subset.refl _⟩, congrArg (cls M ∅) (Subtype.ext (funext fun I => ?_))⟩
    exact congrArg v.1 (Subtype.ext (Finset.subset_empty.mp I.2).symm)

/-- The differential applies the differential of the complex to the values of a cocycle. -/
theorem hochschildDifferential_cls (v : ↥(LinearMap.ker (M.koszulOn S))) :
    M.hochschildDifferential S (cls M S v) = cls M S
      ⟨fun I => M.d (v.1 I), mem_stabilizer_ker
        (M.commute_componentwise_koszulOn S
          (show M.d ∈ M.biCentralizer from TwistedAction.d_mem_biCentralizer M)).eq.symm v.1 v.2⟩ :=
  rfl

/-- The differential squares to zero. -/
theorem hochschildDifferential_sq :
    M.hochschildDifferential S * M.hochschildDifferential S = 0 := by
  rw [hochschildDifferential, ← map_mul]
  convert map_zero (M.hochschildEnd S)
  exact Subtype.ext M.d_comp_d

/-- The left and the right action of a variable of `S` agree on the module. -/
theorem theta_acts_zero {i : Fin n} (hi : i ∈ S) (h : M.theta i ∈ M.biCentralizer) :
    M.hochschildEnd S ⟨M.theta i, h⟩ = 0 :=
  M.hochschildEnd_theta S hi

/-- The exterior generators square to zero and anticommute. -/
theorem hochschildWedge_relations (i j : Fin n) :
    M.hochschildWedge S i * M.hochschildWedge S i = 0 ∧
      M.hochschildWedge S i * M.hochschildWedge S j =
        -(M.hochschildWedge S j * M.hochschildWedge S i) := by
  constructor <;> refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  · refine congrArg (cls M S) (Subtype.ext (?_ : _ = (0 : M.KoszulCochains S)))
    exact LinearMap.congr_fun (M.wedge_mul_self S i) v.1
  · exact congrArg (cls M S) (Subtype.ext (LinearMap.congr_fun (M.wedge_mul_wedge S i j) v.1))

theorem theta_regular (i : Fin n) : (Soergel.regular k n).theta i = 0 :=
  sub_self _

theorem koszulOn_regular (S : Finset (Fin n)) : (Soergel.regular k n).koszulOn S = 0 := by
  rw [koszulOn]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [theta_regular, map_zero, zero_mul]

/-- The cochain that is `1` on the empty set. -/
def unit (S : Finset (Fin n)) : ↥(LinearMap.ker ((Soergel.regular k n).koszulOn S)) :=
  ⟨fun I => if I.1 = ∅ then (1 : MvPolynomial (Fin n) k) else (0 : MvPolynomial (Fin n) k), by
    rw [LinearMap.mem_ker, koszulOn_regular, LinearMap.zero_apply]⟩

/-- On the polynomial ring, the unit has degree `(0, 0, 0)`. -/
theorem unit_mem :
    cls (Soergel.regular k n) S (unit S) ∈ (Soergel.regular k n).hochschildPiece S 0 0 0 := by
  refine ⟨unit S, (mem_koszulPiece _ S).mpr fun I => ?_, rfl⟩
  change (if I.1 = ∅ then (1 : MvPolynomial (Fin n) k) else 0) ∈ polyPiece k n (0 + 2 * 0) ∧ _
  split
  · refine ⟨by simpa using one_mem_polyPiece k n, fun h => absurd ?_ h⟩
    simp [*]
  · exact ⟨zero_mem _, fun _ => if_neg ‹_›⟩

/-- On the polynomial ring, the exterior generator of a variable in `S` takes the unit to a class
that is not zero. -/
theorem wedge_unit_ne_zero [Nontrivial k] {i : Fin n} (hi : i ∈ S) :
    (Soergel.regular k n).hochschildWedge S i (cls (Soergel.regular k n) S (unit S)) ≠ 0 := by
  intro h
  obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
  have h1 : (Soergel.regular k n).exteriorMul S i (unit S).1 ⟨{i}, by simpa using hi⟩ = 0 :=
    congrFun (hψ.symm.trans (LinearMap.congr_fun (koszulOn_regular S) ψ)) _
  rw [exteriorMul_apply, if_pos (Finset.mem_singleton_self i)] at h1
  have hs : koszulSign ({i} : Finset (Fin n)) i = 1 := by simp [koszulSign, Finset.filter_singleton]
  rw [hs, one_smul] at h1
  exact one_ne_zero (α := MvPolynomial (Fin n) k) (Eq.trans (by simp [unit]) h1)

/-- An exterior generator has internal degree `-2` and Hochschild degree `1`. -/
theorem wedge_unit_mem (i : Fin n) :
    (Soergel.regular k n).hochschildWedge S i (cls (Soergel.regular k n) S (unit S)) ∈
      (Soergel.regular k n).hochschildPiece S (-2) 1 0 := by
  refine ⟨⟨(Soergel.regular k n).exteriorMul S i (unit S).1, LinearMap.mem_ker.mpr
      (LinearMap.congr_fun (koszulOn_regular S) _)⟩,
    (mem_koszulPiece _ S).mpr fun I => ?_, rfl⟩
  change (Soergel.regular k n).exteriorMul S i (unit S).1 I ∈ polyPiece k n (-2 + 2 * 1) ∧
    (((I.1.card : ℕ) : ℤ) ≠ 1 → (Soergel.regular k n).exteriorMul S i (unit S).1 I = 0)
  rw [exteriorMul_apply]
  by_cases hi : i ∈ I.1
  · rw [if_pos hi]
    by_cases he : I.1.erase i = ∅
    · have h1 : (unit (k := k) S).1 ⟨I.1.erase i, (Finset.erase_subset _ _).trans I.2⟩ =
          (1 : MvPolynomial (Fin n) k) :=
        if_pos he
      have hmem : (1 : MvPolynomial (Fin n) k) ∈ polyPiece k n (-2 + 2 * 1) := by
        simpa using one_mem_polyPiece k n
      rw [← h1] at hmem
      refine ⟨zsmul_mem hmem _, fun h => absurd ?_ h⟩
      rw [← Finset.insert_erase hi, he]
      simp
    · have h0 : (unit (k := k) S).1 ⟨I.1.erase i, (Finset.erase_subset _ _).trans I.2⟩ = 0 :=
        if_neg he
      rw [h0, smul_zero]
      exact ⟨zero_mem _, fun _ => rfl⟩
  · rw [if_neg hi]
    exact ⟨zero_mem _, fun _ => rfl⟩

/-- In one variable the Hochschild cohomology of degree one of the polynomial ring starts in
internal degree `-2`. -/
theorem regular_piece_ne_bot :
    (Soergel.regular ℚ 1).hochschildPiece Finset.univ (-2) 1 0 ≠ ⊥ := fun h =>
  wedge_unit_ne_zero Finset.univ (Finset.mem_univ (0 : Fin 1))
    ((Submodule.mem_bot ℚ).mp (h.le (wedge_unit_mem Finset.univ (0 : Fin 1))))

/-- For no variable the differential of a crossing is not zero on the module. -/
theorem hochschildDifferential_ne_zero :
    (negativeEH ℚ 2 0).hochschildDifferential ∅ ≠ 0 := by
  intro h
  let m : (negativeEH ℚ 2 0).carrier := ((1 : MvPolynomial (Fin 2) ℚ),
    (0 : TensorProduct (invariants ℚ 2 0) (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)))
  let v : ↥(LinearMap.ker ((negativeEH ℚ 2 0).koszulOn ∅)) :=
    ⟨fun _ => m, LinearMap.mem_ker.mpr (LinearMap.congr_fun (koszulOn_empty _) _)⟩
  have h1 := (hochschildDifferential_cls (negativeEH ℚ 2 0) ∅ v).symm.trans
    (LinearMap.congr_fun h (cls _ ∅ v))
  obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.mk_eq_zero _).mp h1
  have h2 : (negativeEH ℚ 2 0).d m = 0 := congrFun
    (hψ.symm.trans (LinearMap.congr_fun (koszulOn_empty _) ψ)) ⟨∅, Finset.Subset.refl _⟩
  have h3 : unitMap ℚ 2 0 1 + 0 = 0 := congrArg Prod.snd h2
  rw [add_zero] at h3
  have h4 := congrArg (mulMap ℚ 2 0) h3
  rw [map_zero, unitMap_apply, mulMap_mul, unitElement, map_sub, mulMap_tmul, mulMap_tmul,
    mulMap_tmul, one_mul, one_mul, mul_one, one_mul, sub_eq_zero] at h4
  have h5 : lo 2 (0 : Fin (2 - 1)) = hi 2 (0 : Fin (2 - 1)) := MvPolynomial.X_injective h4
  exact absurd h5 (by decide)


/-- The differential of the Koszul complex at a set of variables. -/
theorem koszulOn_value (φ : M.KoszulCochains S) (I : {I : Finset (Fin n) // I ⊆ S}) :
    M.koszulOn S φ I = ∑ i ∈ S, if i ∈ I.1 then
      koszulSign I.1 i • M.theta i (φ ⟨I.1.erase i, (Finset.erase_subset _ _).trans I.2⟩)
    else 0 := by
  rw [koszulOn, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.End.mul_apply, componentwise_apply, exteriorMul_apply]
  split
  · rw [map_zsmul]
  · rw [map_zero]

/-- The Koszul differential squares to zero: the coboundaries are cocycles. -/
theorem koszulOn_sq :
    M.koszulOn S * M.koszulOn S = 0 ∧
      LinearMap.range (M.koszulOn S) ≤ LinearMap.ker (M.koszulOn S) :=
  ⟨M.koszulOn_mul_self S, LinearMap.range_le_ker_iff.mpr (M.koszulOn_mul_self S)⟩

/-- As the Koszul differential squares to zero, every coboundary has a class, and it is zero. -/
theorem cls_coboundary (ψ : M.KoszulCochains S) :
    ∃ h : M.koszulOn S ψ ∈ LinearMap.ker (M.koszulOn S), cls M S ⟨M.koszulOn S ψ, h⟩ = 0 :=
  ⟨(koszulOn_sq M S).2 ⟨ψ, rfl⟩, (Submodule.Quotient.mk_eq_zero _).mpr ⟨ψ, rfl⟩⟩

/-- The module is the direct sum of its parts of the different tridegrees. -/
theorem pieces_isInternal :
    DirectSum.IsInternal fun d : ℤ × ℤ × ℤ => M.hochschildPiece S d.1 d.2.1 d.2.2 :=
  M.isInternal_hochschildPiece S

/-- The differential raises the homological degree by one and keeps the other two degrees. -/
theorem hochschildDifferential_mem {a j b : ℤ} {z : M.HochschildTotal S}
    (hz : z ∈ M.hochschildPiece S a j b) :
    M.hochschildDifferential S z ∈ M.hochschildPiece S a j (b + 1) :=
  M.hochschildDifferential_mem_hochschildPiece S hz

/-- In Hochschild degree zero the module consists of the invariants: the elements on which the
two actions of every variable of `S` agree. -/
theorem degreeZero_equiv (a b : ℤ) :
    Nonempty (↥(M.piece a b ⊓ ⨅ i ∈ S, LinearMap.ker (M.theta i)) ≃ₗ[k]
      ↥(M.hochschildPiece S a 0 b)) := by
  let N : Submodule k M.carrier := M.piece a b ⊓ ⨅ i ∈ S, LinearMap.ker (M.theta i)
  let f : N →ₗ[k] M.KoszulCochains S :=
    LinearMap.pi fun I => if I.1 = ∅ then N.subtype else 0
  have hf : ∀ (m : N) I, f m I = if I.1 = ∅ then (m : M.carrier) else 0 := fun m I => by
    change (if I.1 = ∅ then N.subtype else 0) m = _
    split <;> rfl
  have hθ : ∀ (m : N), ∀ i ∈ S, M.theta i m.1 = 0 := fun m i hi => by
    have h := m.2.2
    simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker] at h
    exact h i hi
  have hker : ∀ m, f m ∈ LinearMap.ker (M.koszulOn S) := fun m => by
    rw [LinearMap.mem_ker]
    funext I
    rw [koszulOn_value]
    refine Finset.sum_eq_zero fun i hi => ?_
    split
    · rw [hf]
      split
      · rw [hθ m i hi, smul_zero]
      · rw [map_zero, smul_zero]
    · rfl
  let g : N →ₗ[k] M.HochschildTotal S := cls M S ∘ₗ f.codRestrict _ hker
  have hinj : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).mpr fun m hm => ?_
    obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.mk_eq_zero _).mp hm
    have h := congrFun hψ ⟨∅, Finset.empty_subset S⟩
    rw [koszulOn_value] at h
    simp only [Finset.notMem_empty, if_false, Finset.sum_const_zero] at h
    have h2 : f m ⟨∅, Finset.empty_subset S⟩ = 0 := h.symm
    exact Subtype.ext (((hf m _).trans (if_pos rfl)).symm.trans h2)
  have hrange : LinearMap.range g = M.hochschildPiece S a 0 b := by
    apply le_antisymm
    · rintro _ ⟨m, rfl⟩
      refine ⟨⟨f m, hker m⟩, (mem_koszulPiece _ S).mpr fun I => ?_, rfl⟩
      change f m I ∈ M.piece (a + 2 * 0) b ∧ (_ → f m I = 0)
      rw [hf, mul_zero, add_zero]
      split
      · exact ⟨m.2.1, fun h => absurd (by simp [*]) h⟩
      · exact ⟨zero_mem _, fun _ => rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      have hv' := (mem_koszulPiece _ S).mp hv
      let m : M.carrier := v.1 ⟨∅, Finset.empty_subset S⟩
      have hm : m ∈ N := by
        refine ⟨by simpa using (hv' ⟨∅, Finset.empty_subset S⟩).1, ?_⟩
        simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker]
        intro i hi
        have h := congrFun (LinearMap.mem_ker.mp v.2) ⟨{i}, by simpa using hi⟩
        rw [koszulOn_value, Finset.sum_eq_single i (fun j _ hj => if_neg (by simpa using hj))
          (absurd hi), if_pos (Finset.mem_singleton_self i)] at h
        simpa [koszulSign, Finset.filter_singleton, m] using h
      refine ⟨⟨m, hm⟩, congrArg (cls M S) (Subtype.ext (funext fun I => ?_))⟩
      refine (hf ⟨m, hm⟩ I).trans ?_
      by_cases hI : I.1 = ∅
      · rw [if_pos hI]
        exact congrArg v.1 (Subtype.ext hI.symm)
      · rw [if_neg hI]
        exact ((hv' I).2 (by simpa using hI)).symm
  exact ⟨(LinearEquiv.ofInjective g hinj).trans (LinearEquiv.ofEq _ _ hrange)⟩

/-- The parts and the differential of the triply graded complex are `hochschildPiece` and
`hochschildDifferential`. -/
theorem hochschildTotal_piece_d (a j b : ℤ) :
    (M.HochschildTotal S).piece a j b = M.hochschildPiece S a j b ∧
      (M.HochschildTotal S).d = M.hochschildDifferential S :=
  ⟨rfl, rfl⟩

theorem koszulOn_identityCone : (identityCone k n).koszulOn S = 0 := by
  rw [koszulOn]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show (identityCone k n).theta i = 0 from sub_self _, map_zero, zero_mul]

/-- The cochain of the complex `R → R` that is `m` at the empty set, as a cocycle. -/
def coneCls (m : (identityCone k n).carrier) : (identityCone k n).HochschildTotal S :=
  cls _ S ⟨fun I => if I.1 = ∅ then m else 0, by
    rw [LinearMap.mem_ker, koszulOn_identityCone, LinearMap.zero_apply]⟩

/-- On the complex `R → R`, with every variable, the differential takes the unit of the first copy
to the unit of the second, and the latter is not zero: it differs from its negative. -/
theorem hochschildDifferential_identityCone :
    (identityCone ℚ n).hochschildDifferential Finset.univ
        (coneCls Finset.univ ((1, 0) : MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ)) =
      coneCls Finset.univ ((0, 1) : MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ) ∧
    coneCls Finset.univ ((0, 1) : MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ) ≠
      -coneCls Finset.univ ((0, 1) : MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ) := by
  constructor
  · refine (hochschildDifferential_cls _ _ _).trans
      (congrArg (cls _ _) (Subtype.ext (funext fun I => ?_)))
    by_cases h : I.1 = ∅
    · exact ((congrArg _ (if_pos h)).trans (identityCone_d_apply ℚ n 1 0)).trans (if_pos h).symm
    · exact ((congrArg _ (if_neg h)).trans (map_zero _)).trans (if_neg h).symm
  · intro h
    rw [eq_neg_iff_add_eq_zero] at h
    unfold coneCls at h
    rw [← map_add] at h
    obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    have h1 := congrFun (hψ.symm.trans (LinearMap.congr_fun (koszulOn_identityCone _) ψ))
      ⟨∅, Finset.empty_subset _⟩
    have h2 : (1 : MvPolynomial (Fin n) ℚ) + 1 = 0 := congrArg Prod.snd h1
    exact two_ne_zero (one_add_one_eq_two.symm.trans h2)

/-- The differential of the triply graded complex has this value as well. -/
theorem hochschildTotal_d_identityCone :
    ((identityCone ℚ n).HochschildTotal Finset.univ).d
        (coneCls Finset.univ ((1, 0) : MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ)) =
      coneCls Finset.univ ((0, 1) : MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ) ∧
    coneCls Finset.univ ((0, 1) : MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ) ≠ 0 :=
  ⟨hochschildDifferential_identityCone.1, fun h => hochschildDifferential_identityCone.2 (by
    rw [h, neg_zero])⟩

section Ext

open CategoryTheory.Abelian DirectSum Checks.Hochschild
open scoped ModuleCat.Algebra

/-- **The module is Hochschild cohomology.** With `R` the polynomial ring in the variables of `S`,
it is the direct sum of Mathlib's groups `Ext_{R ⊗ R}(R, -)` of the terms of the complex, over all
Hochschild degrees `j` and all homological degrees `b`: the parts of the degrees `j` and `b` make up
the group of degree `j` of the term of degree `b`, and the differential is the map that the
differential of the complex induces on these groups by functoriality. -/
theorem hochschildTotal_ext :
    ∃ e : (⨁ p : ℕ × ℤ, Ext (ringModule k S.card) (term (restrictTo M S) p.2) p.1) ≃ₗ[k]
        M.HochschildTotal S,
      (∀ (j : ℕ) (b : ℤ), LinearMap.range (e.toLinearMap ∘ₗ lof k _ _ (j, b)) =
        ⨆ a : ℤ, M.hochschildPiece S a j b) ∧
      ∀ (j : ℕ) (b : ℤ) (x : Ext (ringModule k S.card) (term (restrictTo M S) b) j),
        M.hochschildDifferential S (e (lof k _ _ (j, b) x)) =
          e (lof k _ _ (j, b + 1) (x.comp (Ext.mk₀ (termD (restrictTo M S) b)) (add_zero j))) := by
  refine ⟨totalEquivExt M S, fun j b => le_antisymm ?_ (iSup_le fun a => ?_),
    hochschildDifferential_totalEquivExt M S⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (cohomologyEquivExt (restrictTo M S) j b).surjective x
    induction y using DirectSum.induction_on with
    | zero => simp
    | of a y => exact Submodule.mem_iSup_of_mem a ((range_totalEquivExt M S a j b).le ⟨y, rfl⟩)
    | add y z hy hz =>
      rw [map_add, map_add]
      exact add_mem hy hz
  · rw [← range_totalEquivExt]
    rintro _ ⟨y, rfl⟩
    exact ⟨_, rfl⟩

end Ext

section Values

/-- The polynomial ring with all its variables: the part of Hochschild degree `j` with coefficients
of ordinary degree `d` has rank `C(n, j)` times the number of monomials of degree `d`. -/
theorem finrank_hochschildPiece_regular [Nontrivial k] (j d : ℕ) :
    Module.finrank k ↥((regular k n).hochschildPiece Finset.univ (2 * (d : ℤ) - 2 * (j : ℤ)) j 0) =
      n.choose j * Nat.multichoose n d := by
  obtain ⟨e⟩ := hochschildPiece_equiv (regular k n) (2 * (d : ℤ) - 2 * (j : ℤ)) j 0
  rw [← e.finrank_eq, ← HHH.finrank_regular k n j d]
  exact (HHH.equivOfD (regular k n) rfl _ _ 0).finrank_eq.symm

/-- The parts of the triply graded complex have these ranks as well. -/
theorem finrank_hochschildTotal_piece_regular [Nontrivial k] (j d : ℕ) :
    Module.finrank k ↥(((regular k n).HochschildTotal Finset.univ).piece
      (2 * (d : ℤ) - 2 * (j : ℤ)) j 0) = n.choose j * Nat.multichoose n d :=
  finrank_hochschildPiece_regular j d

/-- The bimodule `B_i` on `n` strands with all the variables, in all internal degrees: the Poincaré
series is `(1 - Q²)⁻ⁿ (1 + Q⁻² A)ⁿ⁻¹ (Q + Q⁻³ A)`. -/
theorem finrank_hochschildPiece_soergel [Nontrivial k] (i : Fin (n - 1)) (j d : ℕ) :
    Module.finrank k ↥((soergel k n i).hochschildPiece Finset.univ (2 * (d : ℤ) + 1) 0 0) =
        Nat.multichoose n d ∧
      Module.finrank k ↥((soergel k n i).hochschildPiece Finset.univ
          (2 * (d : ℤ) - 1 - 2 * (j : ℤ)) ((j : ℤ) + 1) 0) =
        (n - 1).choose (j + 1) * Nat.multichoose n d +
          (n - 1).choose j * Nat.multichoose n (d + 1) ∧
      Module.finrank k ↥((soergel k n i).hochschildPiece Finset.univ (-3 - 2 * (j : ℤ))
          ((j : ℤ) + 1) 0) = (n - 1).choose j ∧
      Module.finrank k ↥((soergel k n i).hochschildPiece Finset.univ (2 * (d : ℤ)) j 0) = 0 := by
  have h (a j : ℤ) : Module.finrank k ↥((soergel k n i).hochschildPiece Finset.univ a j 0) =
      Module.finrank k ((soergel k n i).hochschildCohomology a j 0) := by
    obtain ⟨e⟩ := hochschildPiece_equiv (soergel k n i) a j 0
    exact e.finrank_eq.symm
  simp only [h]
  exact ⟨BottSamelson.finrank_hochschildCohomology_zero k n i d,
    BottSamelson.finrank_hochschildCohomology_succ k n i j d,
    BottSamelson.finrank_hochschildCohomology_bottom k n i j,
    BottSamelson.finrank_hochschildCohomology_of_even k n i (even_two_mul _) j⟩

/-- With all the variables the part of Hochschild degree `j` is Hochschild homology of degree
`n - j`, whose coefficients have the internal degree `a + 2 j`. -/
theorem hochschildPiece_equiv_homology (a j b : ℤ) :
    Nonempty (↥(M.hochschildPiece Finset.univ a j b) ≃ₗ[k]
      hochschildHomology M ((n : ℤ) - j) (a + 2 * j) b) := by
  obtain ⟨e⟩ := hochschildPiece_equiv M a j b
  exact ⟨e.symm.trans (M.hochschildCohomologyEquivHomology a j b)⟩

end Values

section Twisted

open MvPolynomial

/-- The difference of the two variables. -/
abbrev diff : MvPolynomial (Fin 2) ℚ :=
  X 0 - X 1

/-- The polynomials in two variables with the right action interchanged. -/
abbrev swapped : BimoduleComplex ℚ 2 :=
  twistedRegular ℚ 2 (Equiv.swap (0 : Fin 2) 1)

/-- An element of the twisted bimodule as a polynomial. -/
def toPoly : swapped.carrier ≃ₗ[ℚ] MvPolynomial (Fin 2) ℚ :=
  LinearEquiv.refl ℚ _

theorem theta_swapped_zero (x : swapped.carrier) :
    toPoly (swapped.theta 0 x) = diff * toPoly x :=
  (sub_mul (X 0 : MvPolynomial (Fin 2) ℚ) (X 1) (toPoly x)).symm

theorem theta_swapped_one (x : swapped.carrier) :
    toPoly (swapped.theta 1 x) = -(diff * toPoly x) := by
  change (X 1 : MvPolynomial (Fin 2) ℚ) * toPoly x -
    X (Equiv.swap (0 : Fin 2) 1 1) * toPoly x = _
  rw [Equiv.swap_apply_right]
  ring

theorem diff_ne_zero : diff ≠ 0 :=
  sub_ne_zero.mpr fun h => absurd (X_injective h) (by decide)

/-- With the right action interchanged no element but zero has equal actions. -/
theorem swapped_degreeZero (a : ℤ) :
    swapped.hochschildPiece Finset.univ a 0 0 = ⊥ := by
  obtain ⟨e⟩ := degreeZero_equiv swapped Finset.univ a 0
  rw [eq_bot_iff]
  intro z hz
  have h := (e.symm ⟨z, hz⟩).2.2
  simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker] at h
  have h0 := (theta_swapped_zero _).symm.trans
    ((congrArg toPoly (h 0 (Finset.mem_univ 0))).trans (map_zero toPoly))
  have h1 : e.symm ⟨z, hz⟩ = 0 :=
    Subtype.ext (toPoly.map_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left diff_ne_zero))
  exact congrArg Subtype.val (e.symm.map_eq_zero_iff.mp h1)

theorem diff_dvd_sub (p : MvPolynomial (Fin 2) ℚ) :
    diff ∣ p - rename (fun _ : Fin 1 => (0 : Fin 2))
      (rename (fun _ : Fin 2 => (0 : Fin 1)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa [sub_add_sub_comm] using hp.add hq
  | mul_X p i hp =>
    have hx : diff ∣ X i - X 0 := by
      fin_cases i
      · exact ⟨0, by simp⟩
      · exact ⟨-1, by simp⟩
    rw [map_mul, map_mul, rename_X, rename_X]
    convert (hp.mul_right (X i)).add (dvd_mul_of_dvd_right hx
      (rename (fun _ : Fin 1 => (0 : Fin 2)) (rename (fun _ : Fin 2 => (0 : Fin 1)) p))) using 1
    ring

theorem rename_mem_piece {l m : ℕ} (e : Fin l → Fin m) (a : ℤ) {f : MvPolynomial (Fin l) ℚ}
    (hf : f ∈ polyPiece ℚ l a) : rename e f ∈ polyPiece ℚ m a := by
  rw [polyPiece, MvPolynomial.mem_weightedHomogeneousSubmodule] at hf ⊢
  rw [← f.support_sum_monomial_coeff, map_sum]
  simp_rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hf (MvPolynomial.mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem koszulOn_singleton (ψ : swapped.KoszulCochains Finset.univ) :
    toPoly (swapped.koszulOn Finset.univ ψ ⟨{0}, Finset.subset_univ _⟩) =
        diff * toPoly (ψ ⟨∅, Finset.subset_univ _⟩) ∧
      toPoly (swapped.koszulOn Finset.univ ψ ⟨{1}, Finset.subset_univ _⟩) =
        -(diff * toPoly (ψ ⟨∅, Finset.subset_univ _⟩)) := by
  constructor <;> rw [koszulOn_value, Fin.sum_univ_two] <;>
    simp [koszulSign, Finset.filter_singleton]
  · exact theta_swapped_zero _
  · exact theta_swapped_one _

theorem koszulOn_top (ψ : swapped.KoszulCochains Finset.univ) :
    toPoly (swapped.koszulOn Finset.univ ψ ⟨{0, 1}, Finset.subset_univ _⟩) =
      diff * (toPoly (ψ ⟨{1}, Finset.subset_univ _⟩) + toPoly (ψ ⟨{0}, Finset.subset_univ _⟩)) := by
  rw [koszulOn_value, Fin.sum_univ_two, if_pos (by decide), if_pos (by decide),
    show koszulSign ({0, 1} : Finset (Fin 2)) 0 = 1 by decide,
    show koszulSign ({0, 1} : Finset (Fin 2)) 1 = -1 by decide,
    one_smul, neg_one_zsmul, map_add, map_neg, theta_swapped_zero, theta_swapped_one, neg_neg,
    mul_add]
  rfl

/-- The value at the first variable, restricted to the diagonal, as a map on the module. -/
def diagonalValue : swapped.HochschildTotal Finset.univ →ₗ[ℚ] MvPolynomial (Fin 1) ℚ :=
  ((LinearMap.range (swapped.koszulOn Finset.univ)).submoduleOf
    (LinearMap.ker (swapped.koszulOn Finset.univ))).liftQ
    (((rename fun _ : Fin 2 => (0 : Fin 1)).toLinearMap ∘ₗ toPoly.toLinearMap) ∘ₗ
      LinearMap.proj (⟨{0}, Finset.subset_univ _⟩ : {I : Finset (Fin 2) // I ⊆ Finset.univ}) ∘ₗ
        (LinearMap.ker (swapped.koszulOn Finset.univ)).subtype) (by
      rintro v ⟨ψ, hψ⟩
      change rename (fun _ : Fin 2 => (0 : Fin 1)) (toPoly (v.1 ⟨{0}, _⟩)) = 0
      rw [show v.1 = _ from hψ.symm, (koszulOn_singleton ψ).1, map_mul]
      simp)

/-- With the right action interchanged the first Hochschild cohomology in internal degree `a` is
the part of degree `a + 2` of the polynomials in one variable. -/
theorem swapped_degreeOne_equiv (a : ℤ) :
    Nonempty (↥(swapped.hochschildPiece Finset.univ a 1 0) ≃ₗ[ℚ] ↥(polyPiece ℚ 1 (a + 2))) := by
  let P := swapped.hochschildPiece Finset.univ a 1 0
  have hinj : Function.Injective (diagonalValue ∘ₗ P.subtype) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨_, v, hv, rfl⟩ h
    change rename (fun _ : Fin 2 => (0 : Fin 1))
      (toPoly (v.1 ⟨{0}, Finset.subset_univ _⟩)) = 0 at h
    have hv' := (mem_koszulPiece _ _).mp hv
    obtain ⟨f, hf⟩ := diff_dvd_sub (toPoly (v.1 ⟨{0}, Finset.subset_univ _⟩))
    rw [h, map_zero, sub_zero] at hf
    have htop : diff * (toPoly (v.1 ⟨{1}, Finset.subset_univ _⟩) +
        toPoly (v.1 ⟨{0}, Finset.subset_univ _⟩)) = 0 := by
      rw [← koszulOn_top, LinearMap.mem_ker.mp v.2]
      exact map_zero toPoly
    have h1 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp htop).resolve_left diff_ne_zero)
    refine Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr
      ⟨fun I => if I.1 = ∅ then toPoly.symm f else 0, funext fun I => toPoly.injective ?_⟩)
    by_cases hI : ((I.1.card : ℕ) : ℤ) = 1
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by exact_mod_cast hI)
      obtain rfl : I = ⟨{i}, Finset.subset_univ _⟩ := Subtype.ext hi
      fin_cases i
      · refine (koszulOn_singleton _).1.trans ?_
        rw [if_pos rfl, toPoly.apply_symm_apply]
        exact hf.symm
      · refine (koszulOn_singleton _).2.trans ?_
        rw [if_pos rfl, toPoly.apply_symm_apply, ← hf]
        exact h1.symm
    · refine congrArg toPoly (Eq.trans ?_ ((hv' I).2 hI).symm)
      rw [koszulOn_value]
      refine Finset.sum_eq_zero fun i _ => ?_
      split
      next hmem =>
        rw [if_neg, map_zero, smul_zero]
        intro he
        apply hI
        rw [← Finset.insert_erase hmem, show I.1.erase i = ∅ from he]
        simp
      next => rfl
  have hrange : LinearMap.range (diagonalValue ∘ₗ P.subtype) = polyPiece ℚ 1 (a + 2) := by
    apply le_antisymm
    · rintro _ ⟨⟨_, v, hv, rfl⟩, rfl⟩
      have hm : toPoly (v.1 ⟨{0}, Finset.subset_univ _⟩) ∈ polyPiece ℚ 2 (a + 2 * 1) :=
        ((mem_koszulPiece _ _).mp hv ⟨{0}, Finset.subset_univ _⟩).1
      rw [mul_one] at hm
      exact rename_mem_piece _ _ hm
    · intro p hp
      let g : MvPolynomial (Fin 2) ℚ := rename (fun _ : Fin 1 => (0 : Fin 2)) p
      let v : swapped.KoszulCochains Finset.univ := fun I =>
        if I.1 = {0} then toPoly.symm g else if I.1 = {1} then toPoly.symm (-g) else 0
      have hv : v ∈ LinearMap.ker (swapped.koszulOn Finset.univ) := by
        rw [LinearMap.mem_ker]
        funext ⟨I, hI⟩
        apply toPoly.injective
        have : I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = {0, 1} := by revert I; decide
        rcases this with rfl | rfl | rfl | rfl
        · rw [koszulOn_value]
          simp
        · exact (koszulOn_singleton v).1.trans (by simp [v])
        · exact (koszulOn_singleton v).2.trans (by simp [v])
        · exact (koszulOn_top v).trans (by simp [v])
      have hmem : cls swapped Finset.univ ⟨v, hv⟩ ∈ P := by
        refine ⟨⟨v, hv⟩, (mem_koszulPiece _ _).mpr fun I => ?_, rfl⟩
        change toPoly (v I) ∈ polyPiece ℚ 2 (a + 2 * 1) ∧ (_ → v I = 0)
        have hg : g ∈ polyPiece ℚ 2 (a + 2 * 1) := by
          rw [mul_one]
          exact rename_mem_piece _ _ hp
        by_cases h0 : I.1 = {0}
        · simp only [v, if_pos h0, LinearEquiv.apply_symm_apply]
          exact ⟨hg, fun h => absurd (by simp [h0]) h⟩
        · by_cases h1 : I.1 = {1}
          · simp only [v, if_neg h0, if_pos h1, LinearEquiv.apply_symm_apply]
            exact ⟨neg_mem hg, fun h => absurd (by simp [h1]) h⟩
          · simp only [v, if_neg h0, if_neg h1, map_zero]
            exact ⟨zero_mem _, fun _ => trivial⟩
      refine ⟨⟨_, hmem⟩, ?_⟩
      change rename (fun _ : Fin 2 => (0 : Fin 1))
        (toPoly (v ⟨{0}, Finset.subset_univ _⟩)) = p
      rw [show v ⟨{0}, Finset.subset_univ _⟩ = toPoly.symm g from if_pos rfl,
        toPoly.apply_symm_apply, rename_rename]
      convert rename_id_apply p
  exact ⟨(LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hrange)⟩

end Twisted

section Restriction

/-- A complex of bimodules over the polynomials in `n` variables as one over the polynomials in
`m` of them, by restriction of the two actions. -/
def restricted {m : ℕ} (e : Fin m ↪o Fin n) : BimoduleComplex k m where
  carrier := M.carrier
  xl i := M.xl (e i)
  xr i := M.xr (e i)
  xl_comm _ _ := M.xl_comm _ _
  xr_comm _ _ := M.xr_comm _ _
  xl_xr_comm _ _ := M.xl_xr_comm _ _
  piece := M.piece
  isInternal := M.isInternal
  xl_mem _ := M.xl_mem _
  xr_mem _ := M.xr_mem _
  d := M.d
  d_xl _ := M.d_xl _
  d_xr _ := M.d_xr _
  d_mem := M.d_mem
  d_comp_d := M.d_comp_d

variable {m : ℕ} (e : Fin m ↪o Fin n)

/-- The sets of variables inside the chosen ones are the sets of variables of the smaller ring. -/
def subsetsEquiv : {J : Finset (Fin m) // J ⊆ Finset.univ} ≃
    {I : Finset (Fin n) // I ⊆ Finset.univ.map e.toEmbedding} where
  toFun J := ⟨J.1.map e.toEmbedding, Finset.map_subset_map.mpr J.2⟩
  invFun I := ⟨I.1.preimage e e.injective.injOn, Finset.subset_univ _⟩
  left_inv J := Subtype.ext (by ext; simp)
  right_inv I := Subtype.ext (by
    ext i
    simp only [Finset.mem_map, Finset.mem_preimage, RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨_, h, he⟩ => he ▸ h, fun hi => ?_⟩
    obtain ⟨l, -, rfl⟩ := Finset.mem_map.mp (I.2 hi)
    exact ⟨l, hi, rfl⟩)

/-- Cochains of the chosen variables as cochains of the restricted complex. -/
def restrictCochains :
    M.KoszulCochains (Finset.univ.map e.toEmbedding) ≃ₗ[k]
      (restricted M e).KoszulCochains Finset.univ :=
  LinearEquiv.funCongrLeft k M.carrier (subsetsEquiv e)

theorem koszulSign_map (I : Finset (Fin m)) (i : Fin m) :
    koszulSign (I.map e.toEmbedding) (e i) = koszulSign I i := by
  unfold koszulSign
  rw [Finset.filter_map, Finset.card_map]
  congr 3
  ext l
  simp

theorem restrictCochains_koszulOn (φ : M.KoszulCochains (Finset.univ.map e.toEmbedding)) :
    restrictCochains M e (M.koszulOn _ φ) =
      (restricted M e).koszulOn Finset.univ (restrictCochains M e φ) := by
  funext J
  change M.koszulOn _ φ (subsetsEquiv e J) = _
  rw [koszulOn, koszulOn, LinearMap.sum_apply, Finset.sum_apply, LinearMap.sum_apply,
    Finset.sum_apply, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, componentwise_apply, componentwise_apply,
    exteriorMul_apply, exteriorMul_apply]
  change M.theta (e i) _ = M.theta (e i) _
  refine congrArg _ ?_
  have hmem : e i ∈ J.1.map e.toEmbedding ↔ i ∈ J.1 := by simp
  by_cases hi : i ∈ J.1
  · refine ((if_pos (hmem.mpr hi)).trans ?_).trans (if_pos hi).symm
    change koszulSign (J.1.map e.toEmbedding) (e i) • _ = _
    rw [koszulSign_map]
    refine congrArg _ (congrArg φ (Subtype.ext ?_))
    exact (Finset.map_erase e.toEmbedding J.1 i).symm
  · exact ((if_neg (mt hmem.mp hi)).trans rfl).trans (if_neg hi).symm

theorem restrictCochains_mem {a j b : ℤ} {φ : M.KoszulCochains (Finset.univ.map e.toEmbedding)} :
    restrictCochains M e φ ∈ (restricted M e).koszulPiece Finset.univ a j b ↔
      φ ∈ M.koszulPiece _ a j b := by
  rw [mem_koszulPiece, mem_koszulPiece, ← (subsetsEquiv e).forall_congr_right
    (q := fun I => φ I ∈ M.piece (a + 2 * j) b ∧ ((I.1.card : ℤ) ≠ j → φ I = 0))]
  refine forall_congr' fun J => ?_
  change (φ (subsetsEquiv e J) ∈ M.piece _ _ ∧ (_ → φ (subsetsEquiv e J) = 0)) ↔ _
  rw [show (subsetsEquiv e J).1.card = J.1.card from Finset.card_map _]

/-- For a set `S` of variables the module is the Hochschild cohomology over the polynomial ring in
the variables of `S`: its part of each degree is the group `Ext` of that degree of the complex with
the actions restricted to these variables, computed as for all the variables. -/
theorem hochschildPiece_restricted (a j b : ℤ) :
    Nonempty ((restricted M e).hochschildCohomology a j b ≃ₗ[k]
      ↥(M.hochschildPiece (Finset.univ.map e.toEmbedding) a j b)) := by
  obtain ⟨f⟩ := hochschildPiece_equiv (restricted M e) a j b
  let Φ := restrictCochains M e
  have hker : (LinearMap.ker (M.koszulOn (Finset.univ.map e.toEmbedding))).map Φ.toLinearMap =
      LinearMap.ker ((restricted M e).koszulOn Finset.univ) := by
    ext w
    obtain ⟨v, rfl⟩ := Φ.surjective w
    rw [Submodule.mem_map_equiv, Φ.symm_apply_apply, LinearMap.mem_ker, LinearMap.mem_ker,
      ← restrictCochains_koszulOn, LinearEquiv.map_eq_zero_iff]
  let Φ₀ := Φ.ofSubmodules _ _ hker
  have hrange : ((M.koszulBoundaries (Finset.univ.map e.toEmbedding)).submoduleOf _).map
      Φ₀.toLinearMap = ((restricted M e).koszulBoundaries Finset.univ).submoduleOf _ := by
    ext w
    obtain ⟨v, rfl⟩ := Φ₀.surjective w
    rw [Submodule.mem_map_equiv, Φ₀.symm_apply_apply]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨Φ u, (restrictCochains_koszulOn M e u).symm.trans (congrArg Φ hu)⟩
    · rintro ⟨u, hu⟩
      obtain ⟨u, rfl⟩ := Φ.surjective u
      exact ⟨u, Φ.injective ((restrictCochains_koszulOn M e u).trans hu)⟩
  let Ψ := Submodule.Quotient.equiv _ _ Φ₀ hrange
  have hpiece : (M.hochschildPiece (Finset.univ.map e.toEmbedding) a j b).map Ψ.toLinearMap =
      (restricted M e).hochschildPiece Finset.univ a j b := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨Φ₀ v, (restrictCochains_mem M e).mpr hv, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨v, rfl⟩ := Φ₀.surjective w
      exact ⟨_, ⟨v, (restrictCochains_mem M e).mp hw, rfl⟩, rfl⟩
  let g : ↥(M.hochschildPiece (Finset.univ.map e.toEmbedding) a j b) ≃ₗ[k]
      ↥((restricted M e).hochschildPiece Finset.univ a j b) := LinearEquiv.ofSubmodules Ψ _ _ hpiece
  exact ⟨f.trans g.symm⟩

end Restriction

end

end Soergel.HochschildTotalSanity
