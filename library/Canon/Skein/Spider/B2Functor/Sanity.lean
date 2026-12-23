/-
Checks of the interpretations of the B2 spider.
-/
import Canon.Skein.Spider.B2Functor
import Canon.Lemmas.Skein.Spider.B2.Basis
import Canon.Lemmas.Skein.Spider.B2.Corners
import Canon.Lemmas.Skein.Spider.B2.Encode
import Canon.Lemmas.Skein.Spider.B2.Model
import Canon.QuantumGroup.GenericParameterFact
import Canon.Lemmas.WebCategory.Bends
import Canon.Lemmas.WebCategory.FullFaithful
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The interpretations of the B2 spider: an example and values

The state model is an interpretation at every parameter that is not a root of unity, hence over
`ℂ(q)`.  In any interpretation a single strand has a module of dimension four and a double strand
one of dimension five, so no interpretation exchanges them, two single strands give dimension
sixteen, the images of cups and caps satisfy the zigzag, and no cup is killed.  The invariant of
the empty web is the identity and that of a vertex is non-zero.  A single cup is paired by a cap to
the value of a loop, a vertex contracts with a second one to the value of a bigon.  A tetravalent
vertex with two neighbouring legs joined has `q² + q + q⁻¹ + q⁻²` times the invariant of an arc,
which is non-zero, and two tetravalent vertices joined by two arcs give the combination of the
source's relation.  A closed web has the same value in all interpretations.

At `q = 1` the modules of the labels are modules of `sp_4`, and each is its own dual.
-/

namespace Skein.B2.FunctorSanity

open CategoryTheory MonoidalCategory QuantumGroup PresentedBicategory Skein PlanarWebSignature

noncomputable section

/-- Over `ℂ(q)` the spider has an interpretation. -/
theorem nonempty_spiderFunctor_generic : Nonempty (SpiderFunctor (genericParameter ℂ)) :=
  ⟨interpretation _⟩

open LaurentPolynomial in
/-- The value at `q = 1` of a matrix of Laurent polynomials in `q`. -/
def atOne {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ[T;T⁻¹]) : Matrix (Fin n) (Fin n) ℤ :=
  M.map (eval₂ (RingHom.id ℤ) 1)

open LaurentPolynomial in
/-- **The modules of `sp_4`.**  On the module of a label `E_i` and `F_i` act by matrices of Laurent
polynomials in `q`, and `K_i` by powers of `q`.  At `q = 1` these matrices satisfy the relations of
the Chevalley generators of `sp_4`, with the exponents as weights. -/
theorem exists_matrices_classical : ∀ c : Strand,
    ∃ (n : ℕ) (E F : Fin 2 → Matrix (Fin n) (Fin n) ℤ[T;T⁻¹]) (h : Fin 2 → Fin n → ℤ),
      (∀ {K : Type} [Field K] (q : Kˣ) [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)],
        ∃ b : Module.Basis (Fin n) K (strandRep q c).V, ∀ i,
          (strandRep q c).ρ (Uq.E K q _ i) =
              Matrix.toLin b b ((E i).map (eval₂ (Int.castRingHom K) q)) ∧
            (strandRep q c).ρ (Uq.F K q _ i) =
              Matrix.toLin b b ((F i).map (eval₂ (Int.castRingHom K) q)) ∧
            ∀ a, (strandRep q c).ρ (Uq.K K q _ (.single i 1)) (b a) =
              (((q ^ CartanDatum.typeB2.d i) ^ h i a : Kˣ) : K) • b a) ∧
      ∀ i j, ⁅atOne (E i), atOne (F j)⁆ = (if i = j then Matrix.diagonal (h i) else 0) ∧
        ⁅Matrix.diagonal (h i), atOne (E j)⁆ = CartanDatum.typeB2.cartan i j • atOne (E j) ∧
        ⁅Matrix.diagonal (h i), atOne (F j)⁆ = -CartanDatum.typeB2.cartan i j • atOne (F j)
  | .single => by
    have hE (i : Fin 2) : atOne (B2Spin.E i) = B2Spin.E i := by
      ext a b
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [atOne, B2Spin.E]
    have hF (i : Fin 2) : atOne (B2Spin.F i) = B2Spin.F i := by
      ext a b
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [atOne, B2Spin.F]
    refine ⟨4, B2Spin.E, B2Spin.F, ![![1, -1, 1, -1], ![0, 1, -1, 0]], fun {K} _ q _ =>
      ⟨Pi.basisFun K (Fin 4), fun i => ⟨LinearMap.ext fun v => ?_, LinearMap.ext fun v => ?_,
        fun a => ?_⟩⟩, ?_⟩
    · refine (spin_rho q (.raising i) v).trans ((congrArg (Matrix.mulVec · v) ?_).trans
        (LinearMap.congr_fun (DFunLike.congr_fun Matrix.toLin_eq_toLin' _) v).symm)
      ext a b
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [B2Spin.E]
    · refine (spin_rho q (.lowering i) v).trans ((congrArg (Matrix.mulVec · v) ?_).trans
        (LinearMap.congr_fun (DFunLike.congr_fun Matrix.toLin_eq_toLin' _) v).symm)
      ext a b
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [B2Spin.F]
    · refine (spin_rho q (.torus i) (Pi.basisFun K (Fin 4) a)).trans
        (?_ : (B2Spin.K q i).mulVec (Pi.basisFun K (Fin 4) a) =
          (_ : K) • (Pi.basisFun K (Fin 4) a : Fin 4 → K))
      rw [Pi.basisFun_apply, Matrix.mulVec_single_one]
      fin_cases i <;> fin_cases a <;> ext b <;> fin_cases b <;>
        simp [B2Spin.K, CartanDatum.typeB2, Matrix.col]
    · simp only [hE, hF]
      decide +kernel
  | .double => by
    let E : Fin 2 → Matrix (Fin 5) (Fin 5) ℤ[T;T⁻¹] :=
      ![Matrix.single 1 2 (T 1 + T (-1)) + Matrix.single 2 3 1,
        Matrix.single 0 1 1 + Matrix.single 3 4 1]
    let F : Fin 2 → Matrix (Fin 5) (Fin 5) ℤ[T;T⁻¹] :=
      ![Matrix.single 2 1 1 + Matrix.single 3 2 (T 1 + T (-1)),
        Matrix.single 1 0 1 + Matrix.single 4 3 1]
    have hE (i : Fin 2) : atOne (E i) = (![Matrix.single 1 2 2 + Matrix.single 2 3 1,
        Matrix.single 0 1 1 + Matrix.single 3 4 1] : Fin 2 → Matrix (Fin 5) (Fin 5) ℤ) i := by
      ext a b
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [atOne, E]
    have hF (i : Fin 2) : atOne (F i) = (![Matrix.single 2 1 1 + Matrix.single 3 2 2,
        Matrix.single 1 0 1 + Matrix.single 4 3 1] : Fin 2 → Matrix (Fin 5) (Fin 5) ℤ) i := by
      ext a b
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [atOne, F]
    refine ⟨5, E, F, fun i a => B2Fundamental.weight a i, fun {K} _ q _ =>
      ⟨Pi.basisFun K (Fin 5), fun i => ⟨LinearMap.ext fun v => ?_, LinearMap.ext fun v => ?_,
        fun a => ?_⟩⟩, ?_⟩
    · refine (fundamental_rho q (.raising i) v).trans ((congrArg (Matrix.mulVec · v) ?_).trans
        (LinearMap.congr_fun (DFunLike.congr_fun Matrix.toLin_eq_toLin' _) v).symm)
      ext a b
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [B2Fundamental.e, E, qInt_two_eq]
    · refine (fundamental_rho q (.lowering i) v).trans ((congrArg (Matrix.mulVec · v) ?_).trans
        (LinearMap.congr_fun (DFunLike.congr_fun Matrix.toLin_eq_toLin' _) v).symm)
      ext a b
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [B2Fundamental.f, F, qInt_two_eq]
    · refine (fundamental_rho q (.torus i) (Pi.basisFun K (Fin 5) a)).trans
        (?_ : (weightTorus CartanDatum.typeB2 q B2Fundamental.weight i).mulVec
          (Pi.basisFun K (Fin 5) a) = (_ : K) • (Pi.basisFun K (Fin 5) a : Fin 5 → K))
      rw [Pi.basisFun_apply, Matrix.mulVec_single_one]
      ext b
      by_cases hb : b = a
      · subst hb
        simp [weightTorus, Matrix.col]
      · simp [weightTorus, Matrix.col, hb, Matrix.diagonal_apply_ne]
    · simp only [hE, hF]
      decide +kernel

variable {K : Type} [Field K] (q : Kˣ) [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The modules of the two labels are self-dual. -/
theorem nonempty_strandRep_dual_iso (c : Strand) :
    Nonempty ((strandRep q c)ᘁ ≅ strandRep q c) := by
  let F := (interpretation q).functor
  let e : F.obj (PlanarWebCategory.ofColour (relations q) c) ≅ strandRep q c :=
    (interpretation q).strandIso c
  let _ : ExactPairing (PlanarWebCategory.ofColour (relations q) c)
    (PlanarWebCategory.ofColour (relations q) c) :=
    PlanarWebCategory.strandPairing (relations q) (c : signature.Colour)
  let _ := Functor.Monoidal.mapExactPairing F (PlanarWebCategory.ofColour (relations q) c)
    (PlanarWebCategory.ofColour (relations q) c)
  let p : ExactPairing (strandRep q c) (strandRep q c) := exactPairingCongr e.symm e.symm
  exact ⟨rightDualIso inferInstance p⟩

/-- The modules of the two labels have the dimensions `4` and `5`. -/
theorem finrank_strandRep :
    Module.finrank K (strandRep q .single).V = 4 ∧
      Module.finrank K (strandRep q .double).V = 5 :=
  ⟨Module.finrank_fin_fun K, Module.finrank_fin_fun K⟩

variable {q}

/-- Isomorphic representations have the same dimension. -/
theorem finrank_eq_of_iso {A : Type} [Ring A] [Algebra K A] {M N : Hopf.FDRep K A} (e : M ≅ N) :
    Module.finrank K M.V = Module.finrank K N.V :=
  LinearEquiv.finrank_eq
    { e.hom.1 with
      invFun := e.inv.1
      left_inv := fun x => DFunLike.congr_fun (congrArg Subtype.val e.hom_inv_id) x
      right_inv := fun x => DFunLike.congr_fun (congrArg Subtype.val e.inv_hom_id) x }

/-- A single strand gets dimension `4`, a double strand `5` and two single strands `16`. -/
theorem finrank_obj (Φ : SpiderFunctor q) :
    Module.finrank K (Φ.functor.obj ⟨[.single]⟩).V = 4 ∧
      Module.finrank K (Φ.functor.obj ⟨[.double]⟩).V = 5 ∧
        Module.finrank K (Φ.functor.obj ⟨[.single, .single]⟩).V = 16 := by
  refine ⟨(finrank_eq_of_iso (Φ.strandIso .single)).trans (finrank_strandRep q).1,
    (finrank_eq_of_iso (Φ.strandIso .double)).trans (finrank_strandRep q).2, ?_⟩
  have h := finrank_eq_of_iso (PlanarWebCategory.wordIso Φ.functor Φ.strandIso
    [.single, .single])
  refine h.trans ?_
  change Module.finrank K (TensorProduct K (Fin 4 → K) (TensorProduct K (Fin 4 → K) K)) = 16
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, Module.finrank_self,
    Module.finrank_fin_fun]

/-- No interpretation gives a double strand the module of a single one. -/
theorem isEmpty_double_iso (Φ : SpiderFunctor q) :
    IsEmpty (Φ.functor.obj ⟨[.double]⟩ ≅ B2Fundamental.V₁ q) :=
  ⟨fun e => by
    have h := ((finrank_obj Φ).2.1).symm.trans (finrank_eq_of_iso e)
    change 5 = Module.finrank K (Fin 4 → K) at h
    rw [Module.finrank_fin_fun] at h
    omega⟩

/-- An interpretation keeps the duality of the spider: the images of a cup and of a cap, with a
strand beside them, compose to the identity of the strand, so a stitch goes to a contraction. -/
theorem map_zigzag (Φ : SpiderFunctor q) (c : Strand) :
    Φ.functor.map ((λ_ (PlanarWebCategory.ofColour (relations q) c)).inv ≫
        PlanarWebCategory.cup (relations q) c ▷ PlanarWebCategory.ofColour (relations q) c ≫
        PlanarWebCategory.homMk
          (s := (PlanarWebCategory.ofColour (relations q) c ⊗
            PlanarWebCategory.ofColour (relations q) c) ⊗
              PlanarWebCategory.ofColour (relations q) c)
          (t := PlanarWebCategory.ofColour (relations q) c)
          (layer K [c] (.cap (signature.dual c)) [])
          (PlanarWebCategory.layer_mem_webSpan rfl rfl)) = 𝟙 _ := by
  rw [← Φ.functor.map_id]
  congr 1
  refine Eq.trans ?_ (PlanarWebCategory.diagEq_zigzagLeft (relations q) c).mk_eq
  let X : Spider q := PlanarWebCategory.ofColour (relations q) c
  rw [show (λ_ X).inv = eqToHom (congrArg PlanarWebCategory.mk (List.nil_append X.word)).symm
    from rfl, PlanarWebCategory.eqToHom_eq_homMk]
  exact Hom₂.mk_congr (by simp [layer, whisk_ι, PlanarWebCategory.ofColour])

/-- No cup goes to zero. -/
theorem map_cup_ne_zero (Φ : SpiderFunctor q) (c : Strand) :
    Φ.functor.map (PlanarWebCategory.cup (relations q) c) ≠ 0 := by
  intro h
  let X : Spider q := PlanarWebCategory.ofColour (relations q) c
  have hcup : Φ.functor.map (PlanarWebCategory.cup (relations q) c ▷ X) = 0 := by
    rw [Functor.Monoidal.map_whiskerRight, h]
    simp
  have hzero : (𝟙 (Φ.functor.obj X)) = 0 := by
    rw [← map_zigzag Φ c]
    simp only [Functor.map_comp]
    rw [hcup]
    simp
  have h0 : Module.finrank K (Φ.functor.obj X).V = 0 := by
    have : Subsingleton (Φ.functor.obj X).V :=
      subsingleton_of_forall_eq 0 fun x => DFunLike.congr_fun (congrArg Subtype.val hzero) x
    exact Module.finrank_zero_of_subsingleton
  cases c
  · exact absurd (h0.symm.trans (finrank_obj Φ).1) (by norm_num)
  · exact absurd (h0.symm.trans (finrank_obj Φ).2.1) (by norm_num)

/-- The invariant of the empty web is the identity of the trivial module. -/
theorem invariant_empty (Φ : SpiderFunctor q) :
    Φ.invariant (s := []) (Quot.mk _ ⟨[], by constructor⟩) = 𝟙 _ := by
  have h : expandClass q (Quot.mk _ ⟨([] : List extendedSignature.Layer), by constructor⟩) =
      𝟙 (⟨[]⟩ : Spider q) := Hom₂.mk_congr (by simp [expand])
  unfold SpiderFunctor.invariant
  erw [h, CategoryTheory.Functor.map_id, Category.id_comp]
  simp [PlanarWebCategory.wordIso]
  exact (Functor.Monoidal.εIso Φ.functor).hom_inv_id

/-- A trivalent vertex is a web. -/
theorem vertex_isWeb (i : Fin 3) :
    extendedSignature.IsWeb [] (signature.legs i) [([], .vertex (some i), [])] := by
  fin_cases i <;> (repeat' constructor)

/-- A trivalent vertex has a non-zero invariant. -/
theorem invariant_vertex_ne_zero (Φ : SpiderFunctor q) (i : Fin 3) :
    Φ.invariant (s := signature.legs i)
      (Quot.mk _ ⟨[([], .vertex (some i), [])], vertex_isWeb i⟩) ≠ 0 := by
  intro h
  refine Φ.map_vertex_ne_zero i ?_
  unfold SpiderFunctor.invariant at h
  have e : expandClass q (Quot.mk _ ⟨[([], .vertex (some i), [])], vertex_isWeb i⟩) =
      PlanarWebCategory.vertex (relations q) i := by
    rw [PlanarWebCategory.vertex, PlanarWebCategory.eqToHom_eq_homMk]
    exact Hom₂.mk_congr (by simp [expand, expandPiece, layer, whisk_ι])
  have h' := congrArg (fun f => inv (Functor.LaxMonoidal.ε Φ.functor) ≫ f ≫
    inv (PlanarWebCategory.wordIso Φ.functor Φ.strandIso (signature.legs i)).hom) h
  simpa [e] using h'

/-- The invariant of a single cup, paired by the value of a cap, is the value of a single
loop. -/
theorem invariant_cup_pairing (Φ : SpiderFunctor q) :
    Φ.invariant (s := [.single, .single])
          (Quot.mk _ ⟨[([], .cup .single, [])], by repeat' constructor⟩) ≫
        (PlanarWebCategory.wordIso Φ.functor Φ.strandIso [.single, .single]).inv ≫
          Φ.functor.map (PlanarWebCategory.homMk (rel := relations q) (s := ⟨[.single, .single]⟩)
            (t := 𝟙_ (Spider q)) (layerProd K [([], .cap .single, [])])
            (prod_mem_cells (by repeat' constructor))) ≫
          Functor.OplaxMonoidal.η Φ.functor =
      (-(((q ^ (4 : ℤ) : Kˣ) : K) + ((q ^ (2 : ℤ) : Kˣ) : K) + ((q ^ (-2 : ℤ) : Kˣ) : K) +
          ((q ^ (-4 : ℤ) : Kˣ) : K))) • 𝟙 _ := by
  let v : K := -(((q ^ (4 : ℤ) : Kˣ) : K) + ((q ^ (2 : ℤ) : Kˣ) : K) +
    ((q ^ (-2 : ℤ) : Kˣ) : K) + ((q ^ (-4 : ℤ) : Kˣ) : K))
  let C : List extendedSignature.Layer := [([], .cup .single, [])]
  have hd : PlanarWebCategory.DiagEq (relations q) [] []
      (layer K [] (.cup Strand.single) [] * layer K [] (.cap Strand.single) []) (v • 1) := by
    refine PlanarWebCategory.diagEq_of_rel ?_
      (mul_mem_cells (y := [Strand.single, Strand.single]) ?_ ?_)
      (Submodule.smul_mem _ _ (one_mem_cells () _))
    · rw [neg_smul, sub_neg_eq_add]
      exact Relation.singleLoop
    · exact ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩
    · exact ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩
  have h : expandClass q (Quot.mk _ ⟨C, by repeat' constructor⟩) ≫
        PlanarWebCategory.homMk (rel := relations q) (s := ⟨[.single, .single]⟩)
          (t := 𝟙_ (Spider q)) (layerProd K [([], .cap .single, [])])
          (prod_mem_cells (by repeat' constructor)) = v • 𝟙 (𝟙_ (Spider q)) := by
    refine Eq.trans ?_ hd.mk_eq
    exact Hom₂.mk_congr (by simp [C, expand, expandPiece, layerProd, layer, whisk_ι])
  unfold SpiderFunctor.invariant
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc]
  erw [h, Functor.map_smul, CategoryTheory.Functor.map_id]
  simp [v]

/-- The invariant of a tetravalent vertex is that of the web `H` less that of the pairing `A` of
its legs. -/
theorem invariant_cross (Φ : SpiderFunctor q) :
    Φ.invariant (s := [.single, .single, .single, .single])
        (Quot.mk _ ⟨[([], .vertex none, [])], by repeat' constructor⟩) =
      Φ.invariant (Quot.mk _ ⟨doubleEdgeLayers, doubleEdgeLayers_isWeb⟩) -
        Φ.invariant (s := [.single, .single, .single, .single]) (Quot.mk _
          ⟨[([], .cup .single, []), ([.single, .single], .cup .single, [])],
            by repeat' constructor⟩) := by
  unfold SpiderFunctor.invariant
  rw [← Preadditive.comp_sub, ← Preadditive.sub_comp, ← Functor.map_sub]
  congr 3
  exact Hom₂.mk_congr (by
    simp [expand, expandPiece, crossWeb, hLayers, aLayers, doubleEdgeLayers, layerProd, layer,
      whisk_ι])

/-- The invariant of a trivalent vertex, contracted with the value of a second vertex on two
legs, is the value of a bigon. -/
theorem invariant_vertex_bigon (Φ : SpiderFunctor q) :
    let X : Spider q := ⟨[.double]⟩
    (ρ_ (Φ.functor.obj X)).inv ≫
        Φ.functor.obj X ◁
          (Φ.invariant (s := signature.legs (2 : Fin 3))
              (Quot.mk _ ⟨[([], .vertex (some 2), [])], by repeat' constructor⟩) ≫
            (PlanarWebCategory.wordIso Φ.functor Φ.strandIso (signature.legs (2 : Fin 3))).inv) ≫
          Functor.LaxMonoidal.μ Φ.functor X ⟨signature.legs (2 : Fin 3)⟩ ≫
            Φ.functor.map (PlanarWebCategory.homMk (rel := relations q)
              (s := X ⊗ ⟨signature.legs (2 : Fin 3)⟩) (t := X)
              (layerProd K (bigonLayers.drop 1)) (prod_mem_cells (by repeat' constructor))) =
      (-(qInt q 2 ^ 2)) • 𝟙 _ := by
  intro X
  let V : List extendedSignature.Layer := [([], .vertex (some 2), [])]
  let R := PlanarWebCategory.homMk (rel := relations q)
    (s := X ⊗ ⟨signature.legs (2 : Fin 3)⟩) (t := X)
    (layerProd K (bigonLayers.drop 1)) (prod_mem_cells (by repeat' constructor))
  have hd : PlanarWebCategory.DiagEq (relations q) [Strand.double] [Strand.double]
      (layerProd K bigonLayers) ((-(qInt q 2 ^ 2)) • 1) := by
    refine PlanarWebCategory.diagEq_of_rel ?_ (prod_mem_cells (by repeat' constructor))
      (Submodule.smul_mem _ _ (one_mem_cells_of_eq () rfl))
    rw [neg_smul, sub_neg_eq_add]
    exact Relation.bigon
  have key : (ρ_ X).inv ≫
      X ◁ expandClass q (Quot.mk _ ⟨V, by repeat' constructor⟩) ≫ R =
        (-(qInt q 2 ^ 2)) • 𝟙 X := by
    refine Eq.trans ?_ hd.mk_eq
    rw [show (ρ_ X).inv = eqToHom (congrArg PlanarWebCategory.mk (List.append_nil X.word)).symm
      from rfl, PlanarWebCategory.eqToHom_eq_homMk]
    exact Hom₂.mk_congr (by
      simp [V, bigonLayers, layerProd, layer, whisk_ι, X, expand, expandPiece])
  have h := congrArg Φ.functor.map key
  rw [Functor.map_comp, Functor.map_comp, Functor.map_smul, CategoryTheory.Functor.map_id,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_rightUnitor_inv] at h
  simp only [Category.assoc] at h
  erw [Functor.Monoidal.μ_δ_assoc] at h
  refine Eq.trans ?_ h
  unfold SpiderFunctor.invariant
  erw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rfl

/-- The invariant of a tetravalent vertex with two neighbouring legs joined is
`q² + q + q⁻¹ + q⁻²` times that of an arc, which is not zero, in the source's `q = v ^ 2`. -/
theorem invariant_cross_capped (Φ : SpiderFunctor q) :
    Φ.invariant (s := [.single, .single]) (Quot.mk _ ⟨_, monogonLayers_isWeb true⟩) =
        (((q ^ (4 : ℤ) : Kˣ) : K) + ((q ^ (2 : ℤ) : Kˣ) : K) + ((q ^ (-2 : ℤ) : Kˣ) : K) +
            ((q ^ (-4 : ℤ) : Kˣ) : K)) •
          Φ.invariant (s := [.single, .single])
            (Quot.mk _ ⟨[([], .cup .single, [])], by repeat' constructor⟩) ∧
      Φ.invariant (s := [.single, .single])
        (Quot.mk _ ⟨[([], .cup .single, [])], by repeat' constructor⟩) ≠ 0 := by
  constructor
  · have hc : layer (S := signature) K [] (.cup Strand.single) [] ∈
        webSpan K (S := signature) [] [Strand.single, Strand.single] :=
      PlanarWebCategory.layer_mem_webSpan rfl rfl
    have e : (expandClass q (Quot.mk _ ⟨_, monogonLayers_isWeb true⟩) :
        (⟨[]⟩ : Spider q) ⟶ ⟨[Strand.single, Strand.single]⟩) = loopValue q •
          expandClass q (Quot.mk _ ⟨[([], .cup .single, [])], by repeat' constructor⟩) := by
      refine Eq.trans ?_ (((crossWeb_cap q).mk_eq).trans
        ((Hom₂.mk_smul _ hc).trans (congrArg _ ?_)))
      · exact Hom₂.mk_congr (by
          simp [expand, expandPiece, monogonLayers, cornerVertex, cornerOuter, layer])
      · exact Hom₂.mk_congr (by simp [expand, expandPiece, layer])
    unfold SpiderFunctor.invariant
    erw [e, Functor.map_smul]
    simp [loopValue]
  · intro h
    refine map_cup_ne_zero Φ .single ?_
    unfold SpiderFunctor.invariant at h
    have e : expandClass q (Quot.mk _ ⟨[([], .cup .single, [])], by repeat' constructor⟩) =
        PlanarWebCategory.cup (relations q) Strand.single := by
      exact Hom₂.mk_congr (by simp [expand, expandPiece, layer, whisk_ι])
    have h' := congrArg (fun f => inv (Functor.LaxMonoidal.ε Φ.functor) ≫ f ≫
      inv (PlanarWebCategory.wordIso Φ.functor Φ.strandIso [Strand.single, Strand.single]).hom) h
    simp only [IsIso.inv_hom_id_assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      Limits.comp_zero, Limits.zero_comp] at h'
    exact (congrArg Φ.functor.map e).symm.trans h'

/-- Over `ℂ(q)` some interpretation gives the vertex a non-zero invariant. -/
theorem exists_invariant_vertex_ne_zero :
    ∃ Φ : SpiderFunctor (genericParameter ℂ), Φ.invariant (s := signature.legs (0 : Fin 3))
      (Quot.mk _ ⟨[([], .vertex (some 0), [])], vertex_isWeb 0⟩) ≠ 0 :=
  ⟨interpretation _, invariant_vertex_ne_zero _ 0⟩

/-- Over `ℂ(q)` an interpretation gives the invariant of a vertex the value of a bigon, when
it is contracted with a second vertex. -/
theorem exists_invariant_vertex_bigon :
    ∃ Φ : SpiderFunctor (genericParameter ℂ),
      let X : Spider (genericParameter ℂ) := ⟨[.double]⟩
      (ρ_ (Φ.functor.obj X)).inv ≫
          Φ.functor.obj X ◁
            (Φ.invariant (s := signature.legs (2 : Fin 3))
                (Quot.mk _ ⟨[([], .vertex (some 2), [])], by repeat' constructor⟩) ≫
              (PlanarWebCategory.wordIso Φ.functor Φ.strandIso
                (signature.legs (2 : Fin 3))).inv) ≫
            Functor.LaxMonoidal.μ Φ.functor X ⟨signature.legs (2 : Fin 3)⟩ ≫
              Φ.functor.map (PlanarWebCategory.homMk (rel := relations (genericParameter ℂ))
                (s := X ⊗ ⟨signature.legs (2 : Fin 3)⟩) (t := X)
                (layerProd (RatFunc ℂ) (bigonLayers.drop 1))
                (prod_mem_cells (by repeat' constructor))) =
        (-(qInt (genericParameter ℂ) 2 ^ 2)) • 𝟙 _ :=
  ⟨interpretation _, invariant_vertex_bigon _⟩

/-- Over `ℂ(q)` an interpretation gives a tetravalent vertex with two neighbouring legs joined
`q² + q + q⁻¹ + q⁻²` times the invariant of an arc, which is not zero. -/
theorem exists_invariant_cross_capped :
    ∃ Φ : SpiderFunctor (genericParameter ℂ),
      Φ.invariant (s := [.single, .single]) (Quot.mk _ ⟨_, monogonLayers_isWeb true⟩) =
          (((genericParameter ℂ ^ (4 : ℤ) : (RatFunc ℂ)ˣ) : RatFunc ℂ) +
              ((genericParameter ℂ ^ (2 : ℤ) : (RatFunc ℂ)ˣ) : RatFunc ℂ) +
              ((genericParameter ℂ ^ (-2 : ℤ) : (RatFunc ℂ)ˣ) : RatFunc ℂ) +
              ((genericParameter ℂ ^ (-4 : ℤ) : (RatFunc ℂ)ˣ) : RatFunc ℂ)) •
            Φ.invariant (s := [.single, .single])
              (Quot.mk _ ⟨[([], .cup .single, [])], by repeat' constructor⟩) ∧
        Φ.invariant (s := [.single, .single])
          (Quot.mk _ ⟨[([], .cup .single, [])], by repeat' constructor⟩) ≠ 0 :=
  ⟨interpretation _, invariant_cross_capped _⟩

/-- A closed web is a multiple of the empty one. -/
theorem exists_smul_id (f : 𝟙_ (Spider q) ⟶ 𝟙_ (Spider q)) : ∃ c : K, f = c • 𝟙 _ := by
  let F := (interpretation q).functor
  have : F.Faithful := (full_and_faithful_of_code exists_code_nonElliptic).2
  let g := Functor.LaxMonoidal.ε F ≫ F.map f ≫ Functor.OplaxMonoidal.η F
  have hg : g = g.1 (1 : K) • 𝟙 _ := Hopf.FDRep.hom_ext (LinearMap.ext_ring (mul_one _).symm)
  refine ⟨g.1 (1 : K), F.map_injective ?_⟩
  have h := congrArg (fun x => Functor.OplaxMonoidal.η F ≫ x ≫ Functor.LaxMonoidal.ε F) hg
  simpa [g] using h

/-- There is an interpretation, and a closed web has the same value in all of them. -/
theorem exists_forall_closed_eq : ∃ Φ₀ : SpiderFunctor q,
    ∀ (Φ : SpiderFunctor q) (f : 𝟙_ (Spider q) ⟶ 𝟙_ (Spider q)),
      Functor.LaxMonoidal.ε Φ.functor ≫ Φ.functor.map f ≫ Functor.OplaxMonoidal.η Φ.functor =
        Functor.LaxMonoidal.ε Φ₀.functor ≫ Φ₀.functor.map f ≫
          Functor.OplaxMonoidal.η Φ₀.functor := by
  refine ⟨interpretation q, fun Φ f => ?_⟩
  obtain ⟨c, rfl⟩ := exists_smul_id f
  simp

end

end Skein.B2.FunctorSanity
