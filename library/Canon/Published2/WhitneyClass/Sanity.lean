/-
Tests of maps of classes of Whitney disks.
-/
import Canon.Lemmas.FloerAnalysis.BP.AppendClass
import Canon.Lemmas.HeegaardFloer.ModelDisk
import Canon.Published2.WhitneyClass

/-!
# Tests of maps of classes of Whitney disks

* The induced map sends the class of a disk to the class of its image, the identity to the identity
  and composites to composites.  In the circle the constant disk and the disk that winds once around
  stay in different classes under the identity and come into one class under a constant map.
* The points of `x × {c}` are those of `x` and `c`.  For two families of curves and two more curves
  that meet in the point `c` alone, and meet no curve of the other family, the points of the two
  larger tori are the tuples `x × {c}`.
* The class `φ × {c}` has the multiplicities of `φ` off the point `c`.  In the circle, two classes
  stay different when a point is added.
-/

namespace Published2.WhitneyClassSanity

noncomputable section

open Metric Set

open FloerAnalysis HeegaardFloer HeegaardFloer.ModelDisk SymmetricProductSpace

/-! ### Induced maps -/

section Map

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {Tα Tβ : Set X} {Tα' Tβ' : Set Y} {Tα'' Tβ'' : Set Z} {x y : X}

/-- The induced map sends the class of a Whitney disk `u` to the class of `F ∘ u`. -/
theorem map_mk {F : C(X, Y)} (hα : MapsTo F Tα Tα') (hβ : MapsTo F Tβ Tβ')
    (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u})
    (v : {u : C(closedBall (0 : ℂ) 1, Y) // IsWhitneyDisk Tα' Tβ' (F x) (F y) u})
    (h : ∀ z, v.1 z = F (u.1 z)) :
    WhitneyClass.map F hα hβ (Quot.mk _ u) = Quot.mk _ v :=
  congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z => (h z).symm))

/-- The identity induces the identity. -/
theorem map_id (φ : WhitneyClass Tα Tβ x y) :
    WhitneyClass.map (ContinuousMap.id X) (mapsTo_id Tα) (mapsTo_id Tβ) φ = φ := by
  obtain ⟨u⟩ := φ
  rfl

/-- A composite induces the composite. -/
theorem map_comp {F : C(X, Y)} {G : C(Y, Z)} (hα : MapsTo F Tα Tα') (hβ : MapsTo F Tβ Tβ')
    (hα' : MapsTo G Tα' Tα'') (hβ' : MapsTo G Tβ' Tβ'') (φ : WhitneyClass Tα Tβ x y) :
    WhitneyClass.map (G.comp F) (hα'.comp hα) (hβ'.comp hβ) φ =
      WhitneyClass.map G hα' hβ' (WhitneyClass.map F hα hβ φ) := by
  obtain ⟨u⟩ := φ
  rfl

end Map

/-! ### The circle -/

/-- The class of the constant disk at the point `1` of the circle. -/
def constClass : WhitneyClass (univ : Set Circle) univ 1 1 :=
  Quot.mk _ ⟨ContinuousMap.const _ 1, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => trivial,
    fun _ _ _ => trivial⟩

/-- The class of the disk in the circle that winds once around from `1` to `1`. -/
def windingClass : WhitneyClass (univ : Set Circle) univ 1 1 :=
  Quot.mk _ ⟨wind, fun _ h => wind_of_eq_neg_I h, fun _ h => wind_of_eq_I h, fun _ _ _ => trivial,
    fun _ _ _ => trivial⟩

private theorem homotopicWith_of_eq {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y : X}
    {u v : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}}
    (h : (Quot.mk _ u : WhitneyClass Tα Tβ x y) = Quot.mk _ v) :
    ContinuousMap.HomotopicWith u.1 v.1 (IsWhitneyDisk Tα Tβ x y) := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel a b hab => exact hab
  | refl a => exact ContinuousMap.HomotopicWith.refl a.1 a.2
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Disks of any space whose values under a map `G` to the circle are the constant disk and the
winding disk are not homotopic through Whitney disks. -/
private theorem not_homotopicWith {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y : X}
    {u v : C(closedBall (0 : ℂ) 1, X)} (G : C(X, Circle)) (hu : ∀ z, G (u z) = 1)
    (hv : ∀ z, G (v z) = wind z) (hx : G x = 1) (hy : G y = 1) :
    ¬ ContinuousMap.HomotopicWith u v (IsWhitneyDisk Tα Tβ x y) := by
  rintro ⟨F⟩
  refine not_exists_homotopy_const_wind ⟨⟨fun p => G (F (p.1, rightArc p.2)), ?_⟩,
    fun t => ?_, fun t => ?_, fun s => ?_, fun s => ?_⟩
  · exact G.continuous.comp
      (F.continuous.comp (continuous_fst.prodMk (continuous_rightArc.comp continuous_snd)))
  · exact (congrArg G ((F.prop t).1 _ coe_rightArc_zero)).trans hx
  · exact (congrArg G ((F.prop t).2.1 _ coe_rightArc_one)).trans hy
  · change G (F (0, rightArc s)) = 1
    rw [F.apply_zero]
    exact hu _
  · change G (F (1, rightArc s)) = _
    rw [F.apply_one]
    exact hv _

/-- The identity of the circle keeps the constant disk and the winding disk in different classes. -/
theorem map_id_windingClass_ne :
    WhitneyClass.map (Tα' := univ) (Tβ' := univ) (ContinuousMap.id Circle) (mapsTo_univ _ _)
        (mapsTo_univ _ _) windingClass ≠
      WhitneyClass.map (ContinuousMap.id Circle) (mapsTo_univ _ _) (mapsTo_univ _ _) constClass :=
  fun h => not_homotopicWith (ContinuousMap.id Circle) (fun _ => rfl) (fun _ => rfl) rfl rfl
    (homotopicWith_of_eq h.symm)

/-- A constant map of the circle brings the constant disk and the winding disk into one class. -/
theorem map_const_windingClass :
    WhitneyClass.map (Tα' := univ) (Tβ' := univ) (ContinuousMap.const Circle (1 : Circle))
        (mapsTo_univ _ _) (mapsTo_univ _ _) windingClass =
      WhitneyClass.map (ContinuousMap.const Circle (1 : Circle)) (mapsTo_univ _ _) (mapsTo_univ _ _)
        constClass :=
  rfl

/-! ### Adding a point -/

section AddPoint

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The points of `x × {c}` are `c` and the points of `x`. -/
theorem points_addPoint (c : S) (x : SymmetricProductSpace S d) :
    points (WhitneyClass.addPoint c x) = c ::ₘ points x :=
  rfl

/-- The unordered tuple of `x_1, …, x_d` goes to that of `c, x_1, …, x_d`. -/
theorem addPoint_mk (c : S) (p : Fin d → S) :
    WhitneyClass.addPoint c (SymmetricProductSpace.mk p) =
      SymmetricProductSpace.mk (Fin.cons c p) :=
  SymmetricProductSpace.ext <| by
    rw [points_addPoint, points_mk, points_mk, Multiset.cons_coe, List.ofFn_cons]

/-- Adding a point is injective. -/
theorem addPoint_injective (c : S) :
    Function.Injective (WhitneyClass.addPoint c : SymmetricProductSpace S d → _) := fun x y h =>
  SymmetricProductSpace.ext <| (Multiset.cons_inj_right c).1 <| by
    rw [← points_addPoint, ← points_addPoint, h]

/-- Two more curves `A` and `B` that meet in the point `c` alone, `B` disjoint from the curves `a`:
the points common to the two larger tori are the `x × {c}` for the points `x` common to the tori of
`a` and `b`. -/
theorem torus_inter_torus_cons {a b : Fin d → Set S} {A B : Set S} {c : S} (hAB : A ∩ B = {c})
    (hB : ∀ i, Disjoint B (a i)) :
    torus (Fin.cons A a : Fin (d + 1) → Set S) ∩ torus (Fin.cons B b : Fin (d + 1) → Set S) =
      WhitneyClass.addPoint c '' (torus a ∩ torus b) := by
  ext t
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, ⟨q, hq, hpq⟩⟩
    obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff p q).1 hpq.symm
    have h0 : σ 0 = 0 := by
      rcases Fin.eq_zero_or_eq_succ (σ 0) with h | ⟨i, hi⟩
      · exact h
      · refine absurd (hq 0) fun hB' => Set.disjoint_left.1 (hB i) hB' ?_
        rw [hσ, Function.comp_apply, hi]
        exact hp i.succ
    have hpc : p 0 = c := by
      have : p 0 ∈ A ∩ B := ⟨hp 0, by have := hq 0; rwa [hσ, Function.comp_apply, h0] at this⟩
      rwa [hAB] at this
    have hqc : q 0 = c := by rw [hσ, Function.comp_apply, h0, hpc]
    have hp' : SymmetricProductSpace.mk p =
        WhitneyClass.addPoint c (SymmetricProductSpace.mk (Fin.tail p)) := by
      rw [addPoint_mk, ← hpc, Fin.cons_self_tail]
    have hq' : SymmetricProductSpace.mk q =
        WhitneyClass.addPoint c (SymmetricProductSpace.mk (Fin.tail q)) := by
      rw [addPoint_mk, ← hqc, Fin.cons_self_tail]
    refine ⟨SymmetricProductSpace.mk (Fin.tail p), ⟨⟨_, fun i => hp i.succ, rfl⟩,
      ⟨Fin.tail q, fun i => hq i.succ, ?_⟩⟩, hp'.symm⟩
    exact addPoint_injective c (hq'.symm.trans (hpq.trans hp'))
  · have hc : c ∈ A ∩ B := hAB ▸ rfl
    rintro ⟨-, ⟨⟨p, hp, rfl⟩, ⟨q, hq, hpq⟩⟩, rfl⟩
    refine ⟨⟨Fin.cons c p, fun i => ?_, (addPoint_mk c p).symm⟩,
      ⟨Fin.cons c q, fun i => ?_, ?_⟩⟩
    · exact Fin.cases hc.1 hp i
    · exact Fin.cases hc.2 hq i
    · rw [← hpq, addPoint_mk]

/-- The class `φ × {c}` has the multiplicities of `φ` at the points other than `c`. -/
theorem isClassMultiplicity_timesPoint [ChartedSpace ℂ S] {a b : Fin d → Set S}
    {a' b' : Fin (d + 1) → Set S} {c p : S} {x y : SymmetricProductSpace S d}
    (ha : MapsTo (WhitneyClass.addPoint c) (torus a) (torus a'))
    (hb : MapsTo (WhitneyClass.addPoint c) (torus b) (torus b')) (hp : p ≠ c)
    {φ : WhitneyClass (torus a) (torus b) x y} {n : ℤ} (h : IsClassMultiplicity a b p φ n) :
    IsClassMultiplicity a' b' p (WhitneyClass.timesPoint c ha hb φ) n := by
  obtain ⟨u, hu, rfl, hn⟩ := h
  have he : (WhitneyClass.addPoint c).comp u = BP.appendDisc u c :=
    ContinuousMap.ext fun z => SymmetricProductSpace.ext (points_appendPoint (u z, c)).symm
  refine ⟨(WhitneyClass.addPoint c).comp u, _, rfl, ?_⟩
  rw [he]
  exact BP.hasMultiplicity_appendDisc hp hn

end AddPoint

/-! ### Adding a point in the circle -/

/-- The product of the points of an unordered pair of points of the circle. -/
private def product : C(SymmetricProductSpace Circle 2, Circle) where
  toFun x := (points x).prod
  continuous_toFun := isQuotientMap_mk.continuous_iff.2 <|
    (continuous_finsetProd Finset.univ fun i _ => continuous_apply i).congr fun p => by
      simp [points_mk]

/-- The map of the circle onto its first symmetric product. -/
def single : C(Circle, SymmetricProductSpace Circle 1) :=
  SymmetricProductSpace.mk.comp ⟨fun z _ => z, by fun_prop⟩

/-- In the circle, the classes of the constant disk and of the winding disk stay different when the
point `1` is added. -/
theorem timesPoint_windingClass_ne :
    WhitneyClass.timesPoint (Tα := univ) (Tβ := univ) (Tα' := univ) (Tβ' := univ) 1
      (mapsTo_univ _ _)
        (mapsTo_univ _ _) (WhitneyClass.map single (mapsTo_univ _ _) (mapsTo_univ _ _) windingClass)
          ≠
      WhitneyClass.timesPoint 1 (mapsTo_univ _ _) (mapsTo_univ _ _)
        (WhitneyClass.map single (mapsTo_univ _ _) (mapsTo_univ _ _) constClass) := by
  have key : ∀ z : Circle, product (WhitneyClass.addPoint 1 (single z)) = z := fun z => by
    change (1 ::ₘ points (SymmetricProductSpace.mk fun _ : Fin 1 => z)).prod = z
    rw [points_mk]
    simp
  exact fun h => not_homotopicWith product (fun _ => key 1) (fun z => key (wind z)) (key 1) (key 1)
    (homotopicWith_of_eq h.symm)

end

end Published2.WhitneyClassSanity
