import Canon.Lemmas.ComplementaryLemmas.RelativeCharacterVariety.Comparison
import Canon.Lemmas.ComplementaryLemmas.RelativeCharacterVariety.StarPresentation
import Canon.Lemmas.Skein.Stated.GluedBigons
import Canon.Skein.CharacterVariety.Relative.DiscreteModel
import Canon.Skein.CharacterVariety.Relative.Sanity

/-!
# Discrete models of relative character varieties: examples and properties
-/

noncomputable section

universe u v

open Set CategoryTheory MvPolynomial Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace ComplementaryLemmas.SurfacePresentation

open RelativeCharacter

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type u} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface 𝓝 F} (P : SurfacePresentation S)

/-- **A presentation has the right relations**: a family of values in a group for the generators is
that of a representation of the fundamental groupoid if and only if it satisfies the relations. -/
theorem relations_iff_exists_functor {M : Type*} [Group M] (ρ : P.Generator → M) :
    (∀ v w, ∀ R ∈ P.RL v w, groupValue (P.wordFunctor ρ) R = 1) ↔
      ∃ Φ : FundamentalGroupoid F ⥤ SingleObj M, ∀ β : P.Generator,
        groupValue Φ β.2.2.1 = ρ β := by
  classical
  constructor
  · intro hρ
    obtain ⟨B⟩ : Nonempty P.Spider := inferInstance
    obtain ⟨g, -, hg⟩ := B.exists_groupValue_extension hρ
    let g' (x : F) : M := if h : x ∈ P.V then (g ⟨x, h⟩)⁻¹ else 1
    have hg' (v : P.V) : g' v = (g v)⁻¹ := dif_pos v.2
    let Ψ := B.extension hρ
    refine ⟨{ obj := fun _ => SingleObj.star _
              map := fun {x y} f => (g' y.as * groupValue Ψ f * (g' x.as)⁻¹ : M)
              map_id := fun x => ?_
              map_comp := fun {x y z} f h => ?_ }, fun β => ?_⟩
    · change g' x.as * groupValue Ψ (𝟙 x) * (g' x.as)⁻¹ = 1
      rw [groupValue_id, mul_one, mul_inv_cancel]
    · change g' z.as * groupValue Ψ (f ≫ h) * (g' x.as)⁻¹ =
        g' z.as * groupValue Ψ h * (g' y.as)⁻¹ * (g' y.as * groupValue Ψ f * (g' x.as)⁻¹)
      rw [groupValue_comp]
      group
    · change g' β.2.1 * groupValue Ψ β.2.2.1 * (g' β.1)⁻¹ = ρ β
      rw [hg, hg', hg']
      group
  · rintro ⟨Φ, h⟩ v w R hR
    rw [← funext h]
    exact P.groupValue_of_mem_RL Φ hR

/-- **A presentation has enough generators**: a representation of the fundamental groupoid in a
group is determined on the paths between the chosen points by the values of the generators. -/
theorem groupValue_eq_of_generators {M : Type*} [Group M]
    {Φ Φ' : FundamentalGroupoid F ⥤ SingleObj M}
    (h : ∀ β : P.Generator, groupValue Φ β.2.2.1 = groupValue Φ' β.2.2.1) {v w : F} (hv : v ∈ P.V)
    (hw : w ∈ P.V) (f : (⟨v⟩ : FundamentalGroupoid F) ⟶ ⟨w⟩) :
    groupValue Φ f = groupValue Φ' f := by
  obtain ⟨R, rfl⟩ := P.full.map_surjective (X := P.vertex ⟨v, hv⟩) (Y := P.vertex ⟨w, hw⟩) f
  have key (Φ : FundamentalGroupoid F ⥤ SingleObj M) :=
    P.groupValue_wordFunctor (ρ := fun β => groupValue Φ β.2.2.1) (pathFunctor P.V P.G ⋙ Φ)
      (fun β => congrArg Φ.map (Category.id_comp _)) R
  refine (key Φ).symm.trans (Eq.trans ?_ (key Φ'))
  rw [funext h]

variable (k : Type v) [Field k] {T : Type*} [CommRing T] [Algebra k T]

/-- The points of `R_SL₂(Σ, P)` are the families of matrices for the generators that satisfy the
relations. -/
theorem relations_iff_existsUnique_point (ρ : P.Generator → SL(2, T)) :
    (∀ v w, ∀ R ∈ P.RL v w, groupValue (P.wordFunctor ρ) R = 1) ↔
      ∃! φ : P.RepresentationRing k →ₐ[k] T, ∀ β,
        Matrix.SpecialLinearGroup.map φ.toRingHom (P.matrix k β) = ρ β := by
  constructor
  · exact fun hρ => ⟨P.ofMatrices k ρ hρ, P.map_ofMatrices hρ, fun φ hφ =>
      P.point_eq fun β => (hφ β).trans (P.map_ofMatrices hρ β).symm⟩
  · rintro ⟨φ, hφ, -⟩ v w R hR
    have h := P.map_groupValue_wordFunctor (Matrix.SpecialLinearGroup.map φ.toRingHom)
      (P.matrix k) R
    rw [P.groupValue_matrix k v w R hR, map_one] at h
    simp only [hφ] at h
    exact h.symm

/-- If all chosen points lie on the arcs, then `X_SL₂(Σ, P) = R_SL₂(Σ, P)`. -/
theorem characterRing_eq_top (h : ∀ v ∈ P.V, v ∈ ⋃ a, range (S.edge a)) :
    P.characterRing k = ⊤ := by
  refine eq_top_iff.2 fun f _ T _ _ φ φ' g hg hφ => ?_
  rw [P.point_eq (φ := φ') (φ' := φ) fun β => ?_]
  rw [hφ, hg _ (h _ β.1.2), hg _ (h _ β.2.1.2), one_mul, inv_one, mul_one]

/-- On a surface without arcs and with one chosen point, the functions on `X_SL₂(Σ, P)` are those on
`R_SL₂(Σ, P)` that do not change under conjugation. -/
theorem mem_characterRing_iff_of_isEmpty [IsEmpty S.Edge] [Subsingleton P.V]
    (f : P.RepresentationRing k) : f ∈ P.characterRing k ↔
      ∀ (T : Type (max u v)) [CommRing T] [Algebra k T] (φ φ' : P.RepresentationRing k →ₐ[k] T)
        (A : SL(2, T)), (∀ β, Matrix.SpecialLinearGroup.map φ'.toRingHom (P.matrix k β) =
          A * Matrix.SpecialLinearGroup.map φ.toRingHom (P.matrix k β) * A⁻¹) → φ' f = φ f := by
  refine ⟨fun hf T _ _ φ φ' A h => hf T φ φ' (fun _ => A) (fun v hv => ?_) h,
    fun h T _ _ φ φ' g _ hφ => ?_⟩
  · simp only [iUnion_of_empty, mem_empty_iff_false] at hv
  · rcases isEmpty_or_nonempty P.V with hV | ⟨⟨v⟩⟩
    · exact h T φ φ' 1 fun β => isEmptyElim β.1
    · have hg (w : P.V) : g w = g v := congrArg g (Subsingleton.elim w v)
      exact h T φ φ' (g v) fun β => by rw [hφ, hg β.1, hg β.2.1]

/-- The trace of a loop is a function on `X_SL₂(Σ, P)`. -/
theorem trace_mem_characterRing {v : P.V} (β : P.G v v) :
    (P.matrix k ⟨v, v, β⟩).1.trace ∈ P.characterRing k := by
  intro T _ _ φ φ' g _ hφ
  have h (ψ : P.RepresentationRing k →ₐ[k] T) : ψ (P.matrix k ⟨v, v, β⟩).1.trace =
      (Matrix.SpecialLinearGroup.map ψ.toRingHom (P.matrix k ⟨v, v, β⟩)).1.trace :=
    AddMonoidHom.map_trace ψ _
  rw [h, h, hφ, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

variable {k}

/-- `Ψ_P` takes the class of a representation to the class of its restriction to the generators. -/
theorem comparisonMap_apply (φ : S.RepresentationCoordinateRing k →ₐ[k] k)
    (φ' : P.RepresentationRing k →ₐ[k] k)
    (h : ∀ β, Matrix.SpecialLinearGroup.map φ'.toRingHom (P.matrix k β) = pointMatrix φ β.2.2.1)
    (f : P.characterRing k) : ArcMarkedSurface.GroupoidGenerators.comparisonMap P
      (φ.comp (characterCoordinateRing k S).val) f = φ' f := by
  rw [← P.point_eq (φ := φ.comp (P.restriction k)) fun β =>
    (P.map_restriction φ β).trans (h β).symm]
  rfl

variable (k)

/-- **The comparison map is an isomorphism**, on functions and on points. -/
theorem comparisonMap_bijective : BijOn (P.restriction k) (P.characterRing k)
    (characterCoordinateRing k S) ∧ Function.Bijective
      (ArcMarkedSurface.GroupoidGenerators.comparisonMap P : S.GaugeQuotient k → _) :=
  ⟨P.bijective_restriction k, P.bijective_comparisonMap k⟩

end General

section Examples

variable (k : Type v) [Field k]

/-- The discrete character variety of a disc with one arc is a point, for every presentation. -/
theorem existsUnique_point_disc (P : SurfacePresentation SquareEdgeChart.surface) :
    ∃ x : P.characterRing k →ₐ[k] k, ∀ y, y = x := by
  obtain ⟨x, hx⟩ := existsUnique_gaugeQuotient_disc k
  have h := P.bijective_comparisonMap k
  refine ⟨ArcMarkedSurface.GroupoidGenerators.comparisonMap P x, fun y => ?_⟩
  obtain ⟨z, rfl⟩ := h.2 y
  rw [hx z]

/-- A presentation of the groupoid of the bigon has a generator. -/
theorem nonempty_generator_bigon (P : SurfacePresentation GluedBigons.bigon) :
    Nonempty P.Generator := by
  by_contra hP
  have hE : ∀ v w : PathQuiver P.V P.G, IsEmpty (v ⟶ w) := fun v w => ⟨fun β => hP ⟨⟨v, w, β⟩⟩⟩
  have : ContractibleSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc _ _).contractibleSpace ⟨0, by simp⟩
  obtain ⟨v, ⟨hv, s, rfl⟩, -⟩ := P.existsUnique_mem_edge false
  obtain ⟨w, ⟨hw, t, rfl⟩, -⟩ := P.existsUnique_mem_edge true
  obtain ⟨R, -⟩ := P.full.map_surjective (X := P.vertex ⟨_, hv⟩) (Y := P.vertex ⟨_, hw⟩)
    (somePath (GluedBigons.bigon.edge false s) (GluedBigons.bigon.edge true t))
  obtain ⟨h, -⟩ := FreeGroupoidStar.exists_eq_eqToHom R
  have h1 := GluedBigons.bigon.injective (a₁ := (false, s)) (a₂ := (true, t))
    (congrArg (fun x : P.Word => (x.as : P.V).1) h)
  exact Bool.noConfusion (congrArg Prod.fst h1)

/-- A disc with one arc has a presentation with an interior point, and the entries of the matrix of
a path to this point are not functions on the discrete character variety. -/
theorem exists_notMem_characterRing_disc :
    ∃ (P : SurfacePresentation SquareEdgeChart.surface) (β : P.Generator),
      (P.matrix k β).1 0 0 ∉ P.characterRing k := by
  classical
  have : ContractibleSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc _ _).contractibleSpace ⟨0, by simp⟩
  let x : SquareEdgeChart.Square := SquareEdgeChart.surface.edge () 0
  let y : SquareEdgeChart.Square := (⟨0, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩)
  have hy : y ∉ range (SquareEdgeChart.surface.edge ()) := by
    rintro ⟨t, ht⟩
    have h := congrArg (fun p : SquareEdgeChart.Square => (p.2 : ℝ)) ht
    have h2 := (SquareEdgeChart.coe_clamp (a := (-1 - 1) / 2)
      ⟨by norm_num, by norm_num⟩).symm.trans h
    norm_num at h2
  have hxy : y ≠ x := fun h => hy ⟨0, h.symm⟩
  let V : Finset SquareEdgeChart.Square := {x, y}
  have hV : ∀ a, ∃! v, v ∈ V ∧ v ∈ range (SquareEdgeChart.surface.edge a) := by
    rintro ⟨⟩
    refine ⟨x, ⟨Finset.mem_insert_self _ _, 0, rfl⟩, fun v hv => ?_⟩
    obtain h | h := Finset.mem_insert.1 hv.1
    · exact h
    · exact (hy (Finset.mem_singleton.1 h ▸ hv.2)).elim
  let c : V := ⟨x, Finset.mem_insert_self _ _⟩
  let d : V := ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  let P : SurfacePresentation SquareEdgeChart.surface := ofStar V hV c
  have hd : d ≠ c := fun h => hxy (congrArg Subtype.val h)
  let β : P.Generator := ⟨c, d, _, somePath_mem_starPaths hd⟩
  refine ⟨P, β, fun h => ?_⟩
  let J : SL(2, k) := ⟨!![0, 1; -1, 0], by simp⟩
  let g : P.V → SL(2, k) := fun v => if v = d then J else 1
  have hR (ρ : P.Generator → SL(2, k)) (v w : P.Word) (R : v ⟶ w) (h : R ∈ P.RL v w) :
      groupValue (P.wordFunctor ρ) R = 1 := (Finset.notMem_empty _ h).elim
  have h1 := h k (P.ofMatrices k (fun _ => 1) (hR _))
    (P.ofMatrices k (fun β => g β.2.1 * 1 * (g β.1)⁻¹) (hR _)) g (fun v hv => ?_) fun β => by
      rw [map_ofMatrices, map_ofMatrices]
  · have h2 := congrFun (congrFun (congrArg Subtype.val (P.map_ofMatrices (k := k)
      (ρ := fun β => g β.2.1 * 1 * (g β.1)⁻¹) (hR _) β)) 0) 0
    have h3 := congrFun (congrFun (congrArg Subtype.val (P.map_ofMatrices (k := k)
      (ρ := fun _ => 1) (hR _) β)) 0) 0
    have h4 : (g d * 1 * (g c)⁻¹).1 0 0 = 1 := h2.symm.trans (h1.trans h3)
    rw [show g d = J from if_pos rfl, show g c = 1 from if_neg hd.symm, mul_one, inv_one,
      mul_one] at h4
    exact zero_ne_one h4
  · refine if_neg ?_
    rintro rfl
    obtain ⟨⟨⟩, hv⟩ := mem_iUnion.1 hv
    exact hy hv

/-- The bigon has a presentation by one path from one arc to the other, and its discrete character
variety is `SL₂`. -/
theorem exists_presentation_bigon :
    ∃ (P : SurfacePresentation GluedBigons.bigon) (β : P.Generator), P.characterRing k = ⊤ ∧
      Function.Bijective fun φ : P.RepresentationRing k →ₐ[k] k =>
        Matrix.SpecialLinearGroup.map φ.toRingHom (P.matrix k β) := by
  classical
  have : ContractibleSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc _ _).contractibleSpace ⟨0, by simp⟩
  let x (b : Bool) : SquareEdgeChart.Square := GluedBigons.bigon.edge b 0
  have hx (a b : Bool) (h : x b ∈ range (GluedBigons.bigon.edge a)) : b = a := by
    obtain ⟨t, ht⟩ := h
    exact (congrArg Prod.fst (GluedBigons.bigon.injective (a₁ := (a, t)) (a₂ := (b, 0)) ht)).symm
  let V : Finset SquareEdgeChart.Square := Finset.univ.image x
  have hV : ∀ a, ∃! v, v ∈ V ∧ v ∈ range (GluedBigons.bigon.edge a) := by
    refine fun a => ⟨x a, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), 0, rfl⟩, ?_⟩
    rintro v ⟨hv, hv'⟩
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hv
    rw [hx a b hv']
  let c (b : Bool) : V := ⟨x b, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hc (v : V) : v = c false ∨ v = c true := by
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 v.2
    cases b
    exacts [Or.inl (Subtype.ext hb.symm), Or.inr (Subtype.ext hb.symm)]
  have hd : c true ≠ c false := fun h => Bool.noConfusion
    (hx false true ⟨0, (congrArg Subtype.val h).symm⟩)
  let P : SurfacePresentation GluedBigons.bigon := ofStar V hV (c false)
  let β : P.Generator := ⟨c false, c true, _, somePath_mem_starPaths hd⟩
  have hβ (β' : P.Generator) : β' = β := by
    obtain ⟨v, w, f, hf⟩ := β'
    obtain ⟨rfl, hw, rfl⟩ := eq_of_mem_starPaths hf
    obtain rfl := (hc w).resolve_left hw
    rfl
  refine ⟨P, β, P.characterRing_eq_top k fun v hv => ?_, fun φ φ' h => P.point_eq fun β' => ?_,
    fun A => ⟨P.ofMatrices k (fun _ => A) fun v w R h => (Finset.notMem_empty _ h).elim,
      P.map_ofMatrices _ β⟩⟩
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hv
    exact mem_iUnion.2 ⟨b, 0, rfl⟩
  · rw [hβ β']
    exact h

end Examples

end ComplementaryLemmas.SurfacePresentation

end
