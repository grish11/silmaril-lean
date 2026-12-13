.bail on
PRAGMA page_size=512;
PRAGMA auto_vacuum=none;
CREATE TABLE t(a TEXT UNIQUE, b INTEGER PRIMARY KEY) STRICT;
CREATE INDEX e ON t(lower(a) COLLATE NOCASE DESC) WHERE b>0;
CREATE TABLE w(k INT PRIMARY KEY) STRICT, WITHOUT ROWID;
CREATE VIEW v AS SELECT a FROM t;
CREATE TRIGGER tr AFTER INSERT ON t BEGIN SELECT new.a,new.b; END;
SELECT rowid,type,name,tbl_name,rootpage,quote(sql) FROM sqlite_schema ORDER BY rowid;
PRAGMA integrity_check;
