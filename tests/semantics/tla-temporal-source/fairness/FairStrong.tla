------------------------------ MODULE FairStrong ------------------------------
(* SF under INSTANCE replay stays outside the admitted slice.               *)
VARIABLES x, y
Strong == SF_<<x, y>>(x' = TRUE /\ y' = FALSE)
================================================================================
