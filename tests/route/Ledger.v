From Stdlib Require Import ZArith.
From DeFiProofs Require Import route.Ledger.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Trading-set outputs

    Reserves [x = 10], input [dx = 5], fee denominator [1000] and
    kept numerator [997]. The round-trip theorems stay in
    [rocq/route/Ledger.v]. *)

Lemma trading_input_at_sample : trading_input 10 5 1000 997 = 14985.
Proof. reflexivity. Qed.

Lemma trading_input_at_zero : trading_input 10 0 1000 997 = 10000.
Proof. reflexivity. Qed.

Lemma round_trip_num_at_sample :
  round_trip_num 10 5 1000 997 = 74476124325.
Proof. reflexivity. Qed.

Lemma round_trip_den_at_sample :
  round_trip_den 10 5 1000 997 = 14970045000.
Proof. reflexivity. Qed.
