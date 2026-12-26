#check Classical.em
#print axioms Classical.em
#print propext
#print Classical.choice
#print Quot.sound

#print Nonempty

/-- 関数の全射性 -/
def Surjective {X Y : Type} (f : X → Y) : Prop :=
  ∀ y : Y, ∃ x : X, f x = y
/-- Surjective を使用する例：高等関数は全射 -/
example : Surjective (fun x : Nat => x) := by
  intro y
  exists y

/-
def SurjectiveEx (X Y : Type) (f : X → Y) : Prop :=
  ∀ y : Y, ∃ x : X, f x = y

example : SujectiveEx (fun x : Nat => x) := by
  sorry
  -/

variable {X Y : Type}

/-- 全射であるような関数 f : X → Y に対して、その右逆関数 g : Y → X を返すような高階関数 -/
noncomputable def inverse (f : X → Y) (hf : Surjective f) : Y → X := by
  -- y : Y が与えられたとする
  intro y

  -- f は全射なので {x // f x = y} は空ではない
  have : Nonempty {x // f x = y} := by
    let ⟨x, hx⟩ := hf y
    exact ⟨⟨x, hx⟩⟩

  -- 選択原理を用いて、 f x = y なる x : X を構成する
  have x := Classical.choice this
  exact x.val

theorem double_negation_of_contra_equiv (P : Prop)
  (contra_equiv : ∀ (P Q : Prop), (¬ P → ¬ Q) ↔ (Q → P)) : ¬¬ P → P := by
  let ⟨hnnn, _⟩ := contra_equiv P (¬¬ P)
  apply hnnn
  intro np
  intro nnp
  exact (nnp np)

#print Or.inl

theorem nem_n_nn : ¬ (P ∨ ¬ P) → ¬ P ∧ ¬¬ P := by
  intro nem
  constructor
  · exact (fun p  => nem (Or.inl p))
  · exact (fun np => nem (Or.inr np))

theorem excluded_middle' (P : Prop) : ¬¬ (P ∨ ¬ P) := by
  intro nem
  let ⟨np, nnp⟩ := nem_n_nn nem
  exact (nnp np)

theorem nn_functor (X Y : Prop) (f : X → Y) : ¬¬ X → ¬¬ Y := by
  intro nnx ny
  exact (nnx (fun x => ny (f x)))

theorem em_nn_elim {P : Prop} : (P ∨ ¬ P) → (¬¬ P → P) := by
  intro em
  cases em
  · case inl p  => exact (fun nnp => p)
  · case inr np =>
    intro nnp
    cases nnp np
  -- · case inr np => exact (fun nnp => nomatch nnp np)

theorem double_negation_elim' (P : Prop) : ¬¬ (¬¬ P → P) := by
  exact (nn_functor (P ∨ ¬ P) (¬¬ P → P) em_nn_elim (excluded_middle' P))

-- 教科書の解答
theorem text_double_negation_elim' (P : Prop) : ¬¬ (¬¬ P → P) := by
  intro h
  have : ¬ P := by
    intro hp
    apply h
    intro hnnp
    exact hp
  apply h
  intro hnnp
  contradiction
-- Agda 版 - ../../../nn-classic.agda
/-
nn-elim-nn-2 : {P : Set} → ¬ ¬ (¬ ¬ P → P)
nn-elim-nn-2 {P} h =
    h ( λ hnnp →
        let contra : ⊥ → P
            contra = λ ()
        in contra (hnnp hnp))
  where
    hnp : ¬ P
    hnp hp = h ( λ hnnp → hp )
 -/
