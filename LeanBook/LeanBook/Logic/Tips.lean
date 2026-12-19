example (P : Prop) : ¬¬¬ P → ¬ P := by
  -- ¬¬¬ P かつ P と仮定する
  intro hn3p hp

  -- ここで ¬¬ P が成り立つ
  have hn2p : ¬¬ P := by
    -- なぜなら、 ¬ P であると仮定したとき
    intro hnp
    -- 仮定の P と矛盾するから
    contradiction

  contradiction

example (P : Prop) : ¬¬¬ P → ¬ P := by
  intro hn3p hp

  -- ここで ¬¬ P が成り立つ
  have : ¬¬ P := by
    intro hnp
    contradiction

  guard_hyp this : ¬¬ P

  contradiction

/-- 排中律の二重否定 -/
example (P : Prop) : ¬¬ (P ∨ ¬ P) := by
  -- ¬ (P ∨ ¬ P) と仮定する
  intro h

  -- ここで、 ¬ P を示せば十分である
  suffices hyp : ¬ P from by
    -- なぜなら、 ¬ P が成り立つなら特に P ∨ ¬ P が成り立つので ..
    have : P ∨ ¬ P := by
      right
      exact hyp

    -- 最初の仮定と矛盾するから
    contradiction

  -- 無事ゴールを ¬ P に帰着できた

  -- 以下、 ¬ P を示す
  guard_target =ₛ ¬ P

  -- P であると仮定する
  intro hq

  -- このとき P ∨ ¬ P が成り立つ
  have : P ∨ ¬ P := by
    left
    exact hq

  -- これは矛盾
  contradiction

example (P : Prop) : (P → True) ↔ True := by
  exact?
  -- imp_true_iff P

example (P : Prop) : (True → P) ↔ P := by
  exact?
  -- true_imp_iff

example (P Q : Prop) (h : ¬ P ↔ Q) : (P → False) ↔ Q := by
  rw [show (P → False) ↔ ¬ P from by rfl]
  rw [h]

example (P Q : Prop) (h : ¬ P ↔ Q) : (P → False) ↔ Q := by
  exact h

example {P : Prop} : P → P := by
  intro hp
  exact hp

/-- 3.2.5 練習問題 -/
example (P : Prop) : ¬ (P ↔ ¬ P) := by
  intro ⟨pnp, npp⟩
  have np : ¬ P := by
    intro p
    exact pnp p p
  exact pnp (npp np) (npp np)

/-- 3.2.5 練習問題 ラムダ式使って縮めた -/
example (P : Prop) : ¬ (P ↔ ¬ P) := by
  intro ⟨pnp, npp⟩
  have p : P := by
    exact npp (fun p => pnp p p)
  exact pnp p p

/-- 3.2.5 模範解答 -/
example (P : Prop) : ¬ (P ↔ ¬ P) := by
  intro h

  have hnp : ¬ P := by
    intro hq
    have : ¬ P := by
      rw [h] at hq
      exact hq
    contradiction

  have hp : P := by
    rw [← h] at hnp
    exact hnp

  contradiction
